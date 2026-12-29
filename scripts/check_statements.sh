#!/usr/bin/env bash
# Independent statement check.
#
# `test/StatementCheck.lean` prints the type and the axioms of every headline result
# the repository proves.  This script re-elaborates that file and compares the
# output with `results/statement-baseline.txt`, so a statement that is silently
# weakened, a strengthened hypothesis, or a new axiom fails even when all the
# proofs still compile.
#
#   scripts/check_statements.sh            check against the baseline
#   scripts/check_statements.sh --update   re-record the baseline
#   scripts/check_statements.sh --self-test  the comparison itself, on made-up outputs of Lean
#
# An output that prints the axioms of no declaration is an error.
#
# It runs under Lake when the package has been resolved (the CI path, where
# `lake exe cache get` has populated Mathlib), and otherwise against the Lean on
# PATH with `LEAN_PATH` pointing at a prebuilt Mathlib (the VM path here).
set -euo pipefail
cd "$(dirname "$0")/.."

# This script, in a temporary tree whose `lean` prints a given output: a changed pin, a `sorry`, an
# error and an empty output have to fail.
if [ "${1:-}" = "--self-test" ]; then
  tree=$(mktemp -d); trap 'rm -rf -- "$tree"' EXIT
  mkdir -p "$tree/scripts" "$tree/bin" "$tree/results" "$tree/test"
  cp "$0" "$tree/scripts/"
  printf '#!/bin/sh\ncat "%s/output"\nexit "$(cat "%s/exit")"\n' "$tree" "$tree" > "$tree/bin/lean"
  chmod +x "$tree/bin/lean"
  pin="a : 1 = 1
'a' depends on axioms: [propext]"
  failures=0
  try() {  # name, expected exit, output of Lean, baseline, exit of Lean
    local got=0
    printf '%s\n' "$3" > "$tree/output"; printf '%s\n' "$4" > "$tree/results/statement-baseline.txt"
    echo "${5:-0}" > "$tree/exit"
    PATH="$tree/bin:$PATH" TMPDIR="$tree" "$tree/scripts/$(basename "$0")" > "$tree/log" 2>&1 || got=1
    [ "$got" = "$2" ] || { failures=$((failures + 1)); echo "FAIL $1: exit $got"; cat "$tree/log"; }
  }
  try 'same statements' 0 "$pin" "$pin"
  try 'changed statement' 1 "${pin/1 = 1/1 = 2}" "$pin"
  try 'new axiom' 1 "${pin/propext/propext, Lean.ofReduceBool}" "$pin"
  try 'statement gone' 1 "$pin" "$pin
b : 2 = 2"
  try 'sorry in the baseline too' 1 "${pin/propext/sorryAx}" "${pin/propext/sorryAx}"
  try 'error' 1 "$pin
x.lean:1:0: error: unknown identifier" "$pin"
  try 'Lean fails' 1 "$pin" "$pin" 1
  try 'nothing printed' 1 '' ''
  echo "check_statements self-test: $([ $failures = 0 ] && echo ok || echo "$failures failure(s)")"
  exit $((failures > 0))
fi

# `--spaces`: check `DerivedCategoriesAndAlgebraicGeometrySpaces` instead (needs `lake build DerivedCategoriesAndAlgebraicGeometrySpaces`).
# `--full`: check `DerivedCategoriesAndAlgebraicGeometryFull` (needs `lake build DerivedCategoriesAndAlgebraicGeometryFull`).
file=test/StatementCheck.lean
baseline=results/statement-baseline.txt
if [ "${1:-}" = "--spaces" ]; then
  shift; file=test/StatementCheckSpaces.lean; baseline=results/statement-baseline-spaces.txt
elif [ "${1:-}" = "--full" ]; then
  shift; file=test/StatementCheckFull.lean; baseline=results/statement-baseline-full.txt
fi
out="${TMPDIR:-.scratch}/statement-check-$(basename "$file" .lean).out"
mkdir -p "$(dirname "$out")"

run_lean() {
  if [ -f lake-manifest.json ] && [ -d .lake/packages ]; then
    lake env lean "$file"
  else
    LEAN_PATH="${LEAN_PATH:-}:." lean "$file"
  fi
}

if ! run_lean > "$out" 2>&1; then
  echo "statement check: $file failed to elaborate" >&2
  cat "$out" >&2
  exit 1
fi

if grep -q "error" "$out"; then
  echo "statement check: elaboration reported errors" >&2
  grep -n "error" "$out" >&2
  exit 1
fi

audits=$(grep -c "depends on axioms" "$out" || true)
if [ "$audits" = 0 ]; then
  echo "statement check: $file prints the axioms of no declaration" >&2
  exit 1
fi

if [ "${1:-}" = "--update" ]; then
  cp "$out" "$baseline"
  echo "statement check: wrote $baseline ($(wc -l < "$baseline") lines)"
  exit 0
fi

if grep -q "sorryAx" "$out"; then
  echo "statement check: a checked declaration depends on sorryAx" >&2
  grep -n "sorryAx" "$out" >&2
  exit 1
fi

if ! diff -u "$baseline" "$out"; then
  echo "statement check: the statements drift from $baseline" >&2
  echo "If the drift is intended, run scripts/check_statements.sh --update and review the diff." >&2
  exit 1
fi

echo "statement check: OK — $audits declarations match $baseline, none depends on sorryAx"
