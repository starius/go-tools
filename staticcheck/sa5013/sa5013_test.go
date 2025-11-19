package sa5013

import (
	"testing"

	"honnef.co/go/tools/analysis/lint/testutil"
)

// TestTestdata runs the standard Staticcheck harness over SA5013's testdata.
func TestTestdata(t *testing.T) {
	testutil.Run(t, SCAnalyzer)
}
