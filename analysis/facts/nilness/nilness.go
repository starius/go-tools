package nilness

import (
	"fmt"
	"go/token"
	"go/types"
	"reflect"

	"honnef.co/go/tools/go/ir"
	"honnef.co/go/tools/go/types/typeutil"
	"honnef.co/go/tools/internal/passes/buildir"

	"golang.org/x/tools/go/analysis"
)

// neverReturnsNilFact denotes that a function's return value will never
// be nil (typed or untyped). The analysis errs on the side of false
// negatives.
type neverReturnsNilFact struct {
	Rets []neverNilness
}

func (*neverReturnsNilFact) AFact() {}
func (fact *neverReturnsNilFact) String() string {
	return fmt.Sprintf("never returns nil: %v", fact.Rets)
}

type Result struct {
	m map[*types.Func][]neverNilness
}

var Analysis = &analysis.Analyzer{
	Name:       "nilness",
	Doc:        "Annotates return values that will never be nil (typed or untyped)",
	Run:        run,
	Requires:   []*analysis.Analyzer{buildir.Analyzer},
	FactTypes:  []analysis.Fact{(*neverReturnsNilFact)(nil)},
	ResultType: reflect.TypeOf((*Result)(nil)),
}

// MayReturnNil reports whether the ret's return value of fn might be a typed or
// untyped nil value. The value of ret is zero-based. When globalOnly is true,
// the only possible nil values are global variables. When nilOnlyIfError is
// true, the return value can only be nil if the same function returns a
// non-nil error result.
//
// The analysis has false positives: MayReturnNil can incorrectly
// report true, but never incorrectly reports false.
func (r *Result) MayReturnNil(fn *types.Func, ret int) (mayBeNil bool, globalOnly bool, nilOnlyIfErr bool) {
	if !typeutil.IsPointerLike(fn.Type().(*types.Signature).Results().At(ret).Type()) {
		return false, false, false
	}
	if len(r.m[fn]) == 0 {
		return true, false, false
	}

	v := r.m[fn][ret]
	return v != neverNil, v == onlyGlobal, v == nilOnlyIfError
}

func run(pass *analysis.Pass) (any, error) {
	seen := map[*ir.Function]struct{}{}
	out := &Result{
		m: map[*types.Func][]neverNilness{},
	}
	for _, fn := range pass.ResultOf[buildir.Analyzer].(*buildir.IR).SrcFuncs {
		impl(pass, fn, seen)
	}

	for _, fact := range pass.AllObjectFacts() {
		out.m[fact.Object.(*types.Func)] = fact.Fact.(*neverReturnsNilFact).Rets
	}

	return out, nil
}

type neverNilness uint8

const (
	neverNil       neverNilness = 1
	onlyGlobal     neverNilness = 2
	nilOnlyIfError neverNilness = 3
	nilly          neverNilness = 4
)

func (n neverNilness) String() string {
	switch n {
	case neverNil:
		return "never"
	case onlyGlobal:
		return "global"
	case nilOnlyIfError:
		return "nilOnlyIfError"
	case nilly:
		return "nil"
	default:
		return "BUG"
	}
}

func impl(pass *analysis.Pass, fn *ir.Function, seenFns map[*ir.Function]struct{}) []neverNilness {
	if fn.Object() == nil {
		// TODO(dh): support closures
		return nil
	}
	if fact := new(neverReturnsNilFact); pass.ImportObjectFact(fn.Object(), fact) {
		return fact.Rets
	}
	if fn.Pkg != pass.ResultOf[buildir.Analyzer].(*buildir.IR).Pkg {
		return nil
	}
	if fn.Blocks == nil {
		return nil
	}
	if _, ok := seenFns[fn]; ok {
		// break recursion
		return nil
	}

	seenFns[fn] = struct{}{}

	seen := map[ir.Value]struct{}{}

	var mightReturnNil func(v ir.Value) neverNilness
	mightReturnNil = func(v ir.Value) neverNilness {
		if _, ok := seen[v]; ok {
			// break cycle
			return nilly
		}
		if !typeutil.IsPointerLike(v.Type()) {
			return neverNil
		}
		seen[v] = struct{}{}
		switch v := v.(type) {
		case *ir.MakeInterface:
			return mightReturnNil(v.X)
		case *ir.Convert:
			return mightReturnNil(v.X)
		case *ir.SliceToArrayPointer:
			if typeutil.CoreType(v.Type()).(*types.Pointer).Elem().Underlying().(*types.Array).Len() == 0 {
				return mightReturnNil(v.X)
			} else {
				// converting a slice to an array pointer of length > 0 panics if the slice is nil
				return neverNil
			}
		case *ir.Slice:
			return mightReturnNil(v.X)
		case *ir.Phi:
			ret := neverNil
			for _, e := range v.Edges {
				if n := mightReturnNil(e); n > ret {
					ret = n
				}
			}
			return ret
		case *ir.Extract:
			switch d := v.Tuple.(type) {
			case *ir.Call:
				if callee := d.Call.StaticCallee(); callee != nil {
					ret := impl(pass, callee, seenFns)
					if len(ret) == 0 {
						return nilly
					}
					return ret[v.Index]
				} else {
					return nilly
				}
			case *ir.TypeAssert, *ir.Next, *ir.Select, *ir.MapLookup, *ir.TypeSwitch, *ir.Recv, *ir.Sigma:
				// we don't need to look at the Extract's index
				// because we've already checked its type.
				return nilly
			default:
				panic(fmt.Sprintf("internal error: unhandled type %T", d))
			}
		case *ir.Call:
			if callee := v.Call.StaticCallee(); callee != nil {
				ret := impl(pass, callee, seenFns)
				if len(ret) == 0 {
					return nilly
				}
				return ret[0]
			} else {
				return nilly
			}
		case *ir.BinOp, *ir.UnOp, *ir.Alloc, *ir.FieldAddr, *ir.IndexAddr, *ir.Global, *ir.MakeSlice, *ir.MakeClosure, *ir.Function, *ir.MakeMap, *ir.MakeChan:
			return neverNil
		case *ir.Sigma:
			iff, ok := v.From.Control().(*ir.If)
			if !ok {
				return nilly
			}
			binop, ok := iff.Cond.(*ir.BinOp)
			if !ok {
				return nilly
			}
			isNil := func(v ir.Value) bool {
				k, ok := v.(*ir.Const)
				if !ok {
					return false
				}
				return k.Value == nil
			}
			if binop.X == v.X && isNil(binop.Y) || binop.Y == v.X && isNil(binop.X) {
				op := binop.Op
				if v.From.Succs[0] != v.Block() {
					// we're in the false branch, negate op
					switch op {
					case token.EQL:
						op = token.NEQ
					case token.NEQ:
						op = token.EQL
					default:
						panic(fmt.Sprintf("internal error: unhandled token %v", op))
					}
				}
				switch op {
				case token.EQL:
					return nilly
				case token.NEQ:
					return neverNil
				default:
					panic(fmt.Sprintf("internal error: unhandled token %v", op))
				}
			}
			return nilly
		case *ir.ChangeType:
			return mightReturnNil(v.X)
		case *ir.MultiConvert:
			return mightReturnNil(v.X)
		case *ir.Load:
			if _, ok := v.X.(*ir.Global); ok {
				return onlyGlobal
			}
			return nilly
		case *ir.AggregateConst:
			return neverNil
		case *ir.TypeAssert, *ir.ChangeInterface, *ir.Field, *ir.Const, *ir.GenericConst, *ir.Index, *ir.MapLookup, *ir.Parameter, *ir.Recv, *ir.TypeSwitch:
			return nilly
		default:
			panic(fmt.Sprintf("internal error: unhandled type %T", v))
		}
	}
	ret := fn.Exit.Control().(*ir.Return)
	out := make([]neverNilness, len(ret.Results))
	export := false
	errIdx := errorResultIndex(fn.Signature.Results())
	var errValue ir.Value
	if errIdx >= 0 {
		errValue = ret.Results[errIdx]
	}
	for i, res := range ret.Results {
		// OPT(dh): couldn't we check the result type's pointer-likeness early, and skip
		// processing the return value altogether?
		n := mightReturnNil(res)
		if errIdx >= 0 && i != errIdx && typeutil.IsPointerLike(fn.Signature.Results().At(i).Type()) && n == nilly {
			if resultNilOnlyIfError(res, errValue, fn.Exit, mightReturnNil) {
				n = nilOnlyIfError
			}
		}
		out[i] = n
		if n != nilly && typeutil.IsPointerLike(fn.Signature.Results().At(i).Type()) {
			export = true
		}
	}
	if export {
		pass.ExportObjectFact(fn.Object(), &neverReturnsNilFact{out})
	}
	return out
}

// builtinError caches the predeclared error interface for repeated assignability checks.
var builtinError = types.Universe.Lookup("error").Type().Underlying().(*types.Interface)

// errorResultIndex reports the index of the trailing error result, or -1 if the
// function does not return an error. We only care about the final position
// because Go style dictates that errors come last.
func errorResultIndex(results *types.Tuple) int {
	n := results.Len()
	if n == 0 {
		return -1
	}
	last := results.At(n - 1).Type()
	if isErrorType(last) {
		return n - 1
	}
	return -1
}

func isErrorType(t types.Type) bool {
	iface, ok := t.Underlying().(*types.Interface)
	if !ok {
		return false
	}
	return types.AssignableTo(iface, builtinError)
}

// resultNilOnlyIfError reports whether the pointer-like return value can only be
// nil on those control-flow edges where the accompanying error value is
// definitely non-nil. We inspect the return block's predecessors so we can
// correlate the concrete value flowing into each result.
func resultNilOnlyIfError(ptrValue, errValue ir.Value, exit *ir.BasicBlock, nilness func(ir.Value) neverNilness) bool {
	if errValue == nil {
		return false
	}
	preds := exit.Preds
	foundNil := false
	for idx := range preds {
		ptrEdge := valueForPred(ptrValue, idx)
		if !valueIsDefinitelyNil(ptrEdge) {
			continue
		}
		foundNil = true
		errEdge := valueForPred(errValue, idx)
		switch nilness(errEdge) {
		case neverNil, onlyGlobal:
			// definitely non-nil
		default:
			if !valueIsDefinitelyNonNil(errEdge) {
				return false
			}
		}
	}
	return foundNil
}

// valueForPred unwraps a phi value to obtain the operand that flows in from the
// given predecessor. Non-phi values are returned unmodified.
func valueForPred(v ir.Value, predIdx int) ir.Value {
	if phi, ok := v.(*ir.Phi); ok {
		if predIdx < len(phi.Edges) {
			return phi.Edges[predIdx]
		}
	}
	return v
}

// valueIsDefinitelyNil checks the small subset of IR instructions for which we
// can determine with certainty that the produced value is nil.
func valueIsDefinitelyNil(v ir.Value) bool {
	switch v := v.(type) {
	case *ir.Const:
		return v.IsNil()
	case *ir.MakeInterface:
		return valueIsDefinitelyNil(v.X)
	case *ir.Convert:
		return valueIsDefinitelyNil(v.X)
	case *ir.ChangeType:
		return valueIsDefinitelyNil(v.X)
	case *ir.ChangeInterface:
		return valueIsDefinitelyNil(v.X)
	default:
		return false
	}
}

// valueIsDefinitelyNonNil mirrors valueIsDefinitelyNil for values we can prove
// to be non-nil regardless of control flow.
func valueIsDefinitelyNonNil(v ir.Value) bool {
	switch v := v.(type) {
	case *ir.Const:
		return !v.IsNil()
	case *ir.MakeInterface:
		return valueIsDefinitelyNonNil(v.X)
	case *ir.Convert:
		return valueIsDefinitelyNonNil(v.X)
	case *ir.ChangeType:
		return valueIsDefinitelyNonNil(v.X)
	case *ir.ChangeInterface:
		return valueIsDefinitelyNonNil(v.X)
	case *ir.Function, *ir.MakeClosure:
		return true
	default:
		return false
	}
}
