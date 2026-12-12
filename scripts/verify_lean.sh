#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

echo "=== 1. Checking for forbidden sorry / admit / custom axiom / native_decide ==="
if grep -rnE '^[[:space:]]*(sorry|admit|axiom[[:space:]])|native_decide' RamanujanPi GourevitchProof.lean; then
  echo "FAIL: Forbidden declaration or native_decide found!"
  exit 1
fi
echo "OK: Zero sorry / admit / custom axiom / native_decide."

echo "=== 2. Building the proof library ==="
lake build GourevitchProof

echo "=== 3. Running kernel axioms audit ==="
AUDIT_OUT="$(lake env lean RamanujanPi/AxiomAudit.lean 2>&1)"
echo "$AUDIT_OUT"
if echo "$AUDIT_OUT" | grep -qE "sorryAx|error:"; then
  echo "FAIL: Axiom audit reported sorryAx or error."
  exit 1
fi
if ! echo "$AUDIT_OUT" | grep -q "'RamanujanPi.GourevitchUnconditional.gourevitch_series_identity' depends on axioms"; then
  echo "FAIL: Benchmark theorem dependency could not be verified."
  exit 1
fi
AXIOM_LINES="$(echo "$AUDIT_OUT" | tr '\r\n' '  ' | grep -oE 'depends on axioms:[^]]*\]')"
if [ -z "$AXIOM_LINES" ] || echo "$AXIOM_LINES" | grep -vqE '^depends on axioms:[[:space:]]*\[propext,[[:space:]]*Classical\.choice,[[:space:]]*Quot\.sound\]$'; then
  echo "FAIL: Unexpected or non-standard axiom dependency!"
  exit 1
fi

echo "=== ALL LEAN GATES PASSED ==="
