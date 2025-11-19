package sa5013

import (
	"fmt"
	"go/ast"
	"go/types"

	"honnef.co/go/tools/analysis/facts/nilness"
	"honnef.co/go/tools/analysis/lint"
	"honnef.co/go/tools/analysis/report"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/inspect"
	"golang.org/x/tools/go/ast/astutil"
	"golang.org/x/tools/go/ast/inspector"
)

// SCAnalyzer defines the lint.Analyzer used by Staticcheck for SA5013.
var SCAnalyzer = lint.InitializeAnalyzer(&lint.Analyzer{
	Analyzer: &analysis.Analyzer{
		Name:     "SA5013",
		Run:      run,
		Requires: []*analysis.Analyzer{inspect.Analyzer, nilness.Analysis},
	},
	Doc: &lint.RawDocumentation{
		Title:    `Deferring a returned cleanup function before checking for a possible error`,
		Since:    "Unreleased",
		Severity: lint.SeverityWarning,
		MergeIf:  lint.MergeIfAny,
	},
})

// Analyzer exposes the analysis.Analyzer so other tools can reuse SA5013.
var Analyzer = SCAnalyzer.Analyzer

// run looks for assignments of the form `fn() (cleanup, err)` that are
// immediately followed by `defer cleanup()` before err has been inspected.
func run(pass *analysis.Pass) (any, error) {
	nilInfo := pass.ResultOf[nilness.Analysis].(*nilness.Result)
	inspect := pass.ResultOf[inspect.Analyzer].(*inspector.Inspector)

	nodeFilter := []ast.Node{(*ast.BlockStmt)(nil)}
	inspect.Preorder(nodeFilter, func(n ast.Node) {
		block := n.(*ast.BlockStmt)
		for i := 0; i < len(block.List)-1; i++ {
			// We only care about single-call assignments that return at least two
			// values (cleanup and error).
			assign, ok := block.List[i].(*ast.AssignStmt)
			if !ok || len(assign.Rhs) != 1 || len(assign.Lhs) < 2 {
				continue
			}

			call, ok := assign.Rhs[0].(*ast.CallExpr)
			if !ok {
				continue
			}

			// Ensure the last LHS expression is an error result we can reason about.
			errIdent, ok := assign.Lhs[len(assign.Lhs)-1].(*ast.Ident)
			if !ok || errIdent.Name == "_" {
				continue
			}
			if !isErrorType(pass.TypesInfo.TypeOf(errIdent)) {
				continue
			}

			// The statement right after the assignment must be a defer with no args.
			deferStmt, ok := block.List[i+1].(*ast.DeferStmt)
			if !ok {
				continue
			}

			deferCall := deferStmt.Call
			funIdent, ok := astutil.Unparen(deferCall.Fun).(*ast.Ident)
			if !ok || funIdent.Name == "_" {
				continue
			}
			if len(deferCall.Args) != 0 {
				continue
			}

			// Find the assignment operand that matches the deferred identifier.
			cleanupIdx := -1
			var cleanupIdent *ast.Ident
			for j := 0; j < len(assign.Lhs)-1; j++ {
				ident, ok := assign.Lhs[j].(*ast.Ident)
				if !ok || ident.Name == "_" {
					continue
				}
				if pass.TypesInfo.ObjectOf(ident) == pass.TypesInfo.ObjectOf(funIdent) {
					cleanupIdx = j
					cleanupIdent = ident
					break
				}
			}
			if cleanupIdx == -1 {
				continue
			}
			if _, ok := pass.TypesInfo.TypeOf(cleanupIdent).Underlying().(*types.Signature); !ok {
				continue
			}

			fnObj := functionObject(pass, call)
			if fnObj == nil {
				continue
			}
			sig, ok := fnObj.Type().(*types.Signature)
			if !ok {
				continue
			}
			if cleanupIdx >= sig.Results().Len() {
				continue
			}

			// The nilness fact tells us whether the cleanup result only becomes nil
			// when the error is also non-nil—this is the pattern we're warning about.
			_, _, nilOnlyIfErr := nilInfo.MayReturnNil(fnObj, cleanupIdx)
			if !nilOnlyIfErr {
				continue
			}

			report.Report(pass, deferStmt, fmt.Sprintf("cleanup function returned by %s may be nil when err is non-nil; check the error before deferring", report.Render(pass, call.Fun)))
		}
	})

	return nil, nil
}

// builtinError caches the canonical error interface for quick comparisons.
var builtinError = types.Universe.Lookup("error").Type().Underlying().(*types.Interface)

// isErrorType reports whether t implements the predeclared error interface.
func isErrorType(t types.Type) bool {
	if t == nil {
		return false
	}
	iface, ok := t.Underlying().(*types.Interface)
	if !ok {
		return false
	}
	return types.AssignableTo(iface, builtinError)
}

// functionObject resolves the function object for a given call expression.
func functionObject(pass *analysis.Pass, call *ast.CallExpr) *types.Func {
	fun := astutil.Unparen(call.Fun)
	switch fun := fun.(type) {
	case *ast.Ident:
		if obj, ok := pass.TypesInfo.ObjectOf(fun).(*types.Func); ok {
			return obj
		}
	case *ast.SelectorExpr:
		if obj, ok := pass.TypesInfo.ObjectOf(fun.Sel).(*types.Func); ok {
			return obj
		}
	}
	return nil
}
