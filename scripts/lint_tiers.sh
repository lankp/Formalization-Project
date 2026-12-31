#!/usr/bin/env bash
# The declaration linters (`docBlame`, `unusedArguments`, `simpNF`, …) on every tier.
#
#   scripts/lint_tiers.sh            the whole library and the examples (needs `lake build
#                                    DerivedCategoriesAndAlgebraicGeometryFull` and the examples)
#   scripts/lint_tiers.sh --first    the first tier (needs `lake build`)
#   scripts/lint_tiers.sh --spaces   the first two tiers (needs `lake build
#                                    DerivedCategoriesAndAlgebraicGeometrySpaces`)
#   scripts/lint_tiers.sh --update   lint the same and rewrite scripts/nolints.json with all the
#                                    findings (the orchestrator; AGENTS.md, hard rule 4)
#   scripts/lint_tiers.sh --help     this text
#
# Batteries' driver `runLinter M` lints the declarations of the modules whose name begins with the
# first component of `M`, and which `M` imports.  The parts of the library have different first
# components, so this script compiles a temporary module `P.LintTiers` for each part `P`, which
# imports the roots of the tiers, and runs the driver on each with the exceptions of
# scripts/nolints.json.  While such a module is compiled it counts what will be linted, and it
# fails when a tier has no declaration or a file of the tiers is not loaded.  Only declarations of
# the files taken from AxiomMath may have exceptions.
#
# Nothing is built: a missing library is an error.  Exit status: 0 if there is no finding outside
# scripts/nolints.json, 1 otherwise, 2 on a usage error.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

ROOTS=(DerivedCategoriesAndAlgebraicGeometry DerivedCategoriesAndAlgebraicGeometrySpaces DerivedCategoriesAndAlgebraicGeometryFull TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples); UPDATE=()
for a in "$@"; do
  case "$a" in
    --first) ROOTS=(DerivedCategoriesAndAlgebraicGeometry) ;;
    --spaces) ROOTS=(DerivedCategoriesAndAlgebraicGeometry DerivedCategoriesAndAlgebraicGeometrySpaces) ;;
    --update) UPDATE=(--update) ;;
    -h|--help) sed -n '2,/^set -uo/p' "$0" | sed '$d' | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) echo "lint_tiers: unknown option $a" >&2; exit 2 ;;
  esac
done
if [ ${#UPDATE[@]} -gt 0 ] && [ ${#ROOTS[@]} -ne 4 ]; then
  echo "lint_tiers: --update needs the whole library" >&2; exit 2
fi

# Lean looks for `P.…` only in the first folder of its path that has a `P/`: the compiled modules are
# put next to the library's, and removed at the end.
tmp=$(mktemp -d); O=.lake/build/lib/lean; PARTS=()
trap 'rm -rf -- "$tmp" "${PARTS[@]/#/$O/}"' EXIT
grep -rlE --include='*.lean' '^(From|Added to) AxiomMath/Stacks \(' library | sed 's|^library/||; s/\.lean$//; s|/|.|g' > "$tmp/taken"
# The modules that must be loaded: the imports of the roots, and for the whole library every file.
for r in "${ROOTS[@]}"; do
  f="library/${r//.//}"; [ -f "$f.lean" ] || f="library/lean/$r"
  cat "$f.lean" $([ ! -d "$f" ] || find "$f" -name '*.lean')
done | sed -nE 's/^(public )?import (.*)/\2/p' | grep -vE '^(DerivedCategoriesAndAlgebraicGeometry(Spaces|Full)?|Mathlib)(\.|$)' > "$tmp/modules"
if [ ${#ROOTS[@]} -eq 4 ]; then
  find library -mindepth 2 -name '*.lean' -not -path 'library/lean/*' | sed 's|^library/||; s/\.lean$//; s|/|.|g' | grep -vxFf "$tmp/taken" >> "$tmp/modules"
fi
mapfile -t PARTS < <(cut -d. -f1 "$tmp/modules" | sort -u | sed 's|$|/LintTiers.olean|')
cat > "$tmp/LintTiers.lean" <<'LEAN'
import Lean
IMPORTS
open Lean in
run_cmd do
  let env ← getEnv
  let listed ← IO.FS.lines "MODULES"
  let isListed := Std.HashSet.ofArray listed
  let missing := listed.filter fun m ↦ (env.getModuleIdx? m.toName).isNone
  unless missing.isEmpty do
    throwError "{missing.size} module(s) are not loaded: {missing.toList.eraseDups}"
  for name in "ROOTS".splitOn " " do
    let root := name.toName
    let some i := env.getModuleIdx? root | throwError "{root} is not loaded"
    let importsOf (j : ModuleIdx) := env.header.moduleData[j]!.imports.map (·.module)
    let parts := (importsOf i).filter root.isPrefixOf  -- the files a root is divided into
    let tier := (importsOf i ++ (parts.filterMap env.getModuleIdx?).flatMap importsOf).filterMap fun m ↦
      if isListed.contains m.toString then env.getModuleIdx? m else none
    let loaded := Std.HashSet.ofArray tier
    let decls : Nat := env.constants.map₁.fold (init := 0) fun n d _ ↦
      if (env.getModuleIdxFor? d).any loaded.contains then n + 1 else n
    if decls == 0 then throwError "{root}: there is nothing to lint"
    logInfo m!"{root}: {tier.size} modules, {decls} declarations"
  let taken := Std.HashSet.ofArray (← IO.FS.lines "TAKEN")
  let .arr rows := (← IO.ofExcept (Json.parse (← IO.FS.readFile "scripts/nolints.json"))) | throwError "nolints.json"
  let ours := rows.filterMap fun r ↦ do
    let n ← ((← (r.getArrVal? 1).toOption).getStr?).toOption
    let i ← env.getModuleIdxFor? n.toName
    if taken.contains env.header.moduleNames[i.toNat]!.toString then none else some n
  unless ours.isEmpty do throwError "exceptions for files that are not AxiomMath's: {ours}"
LEAN
sed -i "s|MODULES|$tmp/modules|; s|TAKEN|$tmp/taken|; s|ROOTS|${ROOTS[*]}|; s|^IMPORTS\$|$(printf 'import %s\\n' "${ROOTS[@]}")|" "$tmp/LintTiers.lean"
S=0
lake build batteries/runLinter > "$tmp/build" 2>&1 || { cat "$tmp/build"; exit 1; }
lake env lean -R "$tmp" -o "$tmp/LintTiers.olean" "$tmp/LintTiers.lean" \
  | sed 's/^[^ ]*LintTiers\.lean:[0-9:]* //' || exit 1
for p in "${PARTS[@]}"; do
  part=${p%%/*}
  mkdir -p "$O/$part"; cp "$tmp/LintTiers.olean" "$O/$p"
  lake env .lake/packages/batteries/.lake/build/bin/runLinter --no-build "${UPDATE[@]}" "$part.LintTiers" || S=1
  [ ${#UPDATE[@]} -eq 0 ] || cp scripts/nolints.json "$tmp/$part.json"
done
if [ ${#UPDATE[@]} -gt 0 ]; then  # the driver writes the exceptions of one part
  python3 - "$tmp"/*.json > "$tmp/all" <<'PY' && cp "$tmp/all" scripts/nolints.json
import json, sys
rows = sorted({tuple(row) for path in sys.argv[1:] for row in json.load(open(path))})
print("[" + ",\n ".join(json.dumps(row, ensure_ascii=False) for row in rows) + "]")
PY
fi
exit $S
