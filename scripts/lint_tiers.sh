#!/usr/bin/env bash
# The declaration linters (`docBlame`, `unusedArguments`, `simpNF`, …) on every tier.
#
#   scripts/lint_tiers.sh            the whole library and the examples (needs `lake build
#                                    FourierMukaiFull FourierMukaiExamples`)
#   scripts/lint_tiers.sh --spaces   the first two tiers (needs `lake build FourierMukaiSpaces`)
#   scripts/lint_tiers.sh --update   lint the whole library and rewrite scripts/nolints.json with
#                                    all its findings (the orchestrator; AGENTS.md, hard rule 4);
#                                    the examples have no exceptions
#   scripts/lint_tiers.sh --help     this text
#
# Batteries' driver `runLinter M` lints the declarations of the modules whose name begins with the
# first component of `M`.  The modules of all tiers are `FourierMukai.…`, so `runLinter
# FourierMukai` sees only the first tier, the modules its root imports, and `runLinter
# FourierMukaiFull` sees none.  This script compiles a temporary module
# `FourierMukai.LintTiers` that imports the roots of the tiers, and runs the driver on it with the
# exceptions of scripts/nolints.json.  While that module is compiled it counts what will be linted,
# and it fails when a tier has no declaration or a file of the tiers is not loaded.
#
# Nothing is built: a missing library is an error.  Exit status: 0 if there is no finding outside
# scripts/nolints.json, 1 otherwise, 2 on a usage error.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

ROOTS=(FourierMukai FourierMukaiSpaces FourierMukaiFull FourierMukaiExamples); UPDATE=()
for a in "$@"; do
  case "$a" in
    --spaces) ROOTS=(FourierMukai FourierMukaiSpaces) ;;
    --update) ROOTS=(FourierMukai FourierMukaiSpaces FourierMukaiFull); UPDATE=(--update) ;;
    -h|--help) sed -n '2,/^set -uo/p' "$0" | sed '$d' | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) echo "lint_tiers: unknown option $a" >&2; exit 2 ;;
  esac
done
if [ ${#UPDATE[@]} -gt 0 ] && [ ${#ROOTS[@]} -ne 3 ]; then
  echo "lint_tiers: --update needs the whole library" >&2; exit 2
fi

# Lean looks for `FourierMukai.…` only in the first folder of its path that has a `FourierMukai/`:
# the compiled module is put next to the library's, and removed at the end.
tmp=$(mktemp -d); O=.lake/build/lib/lean/FourierMukai/LintTiers.olean
trap 'rm -rf -- "$tmp" "$O"' EXIT
# The modules that must be loaded: the imports of the roots, and for the whole library every file.
sed -nE 's/^(public )?import (FourierMukai[A-Za-z]*\.[^ ]*).*/\2/p' "${ROOTS[@]/%/.lean}" > "$tmp/modules"
if [ ${#ROOTS[@]} -ge 3 ]; then
  find FourierMukai -name '*.lean' | sed 's/\.lean$//; s|/|.|g' >> "$tmp/modules"
fi
cat > "$tmp/LintTiers.lean" <<'LEAN'
import Lean
IMPORTS
open Lean in
run_cmd do
  let env ← getEnv
  let listed ← IO.FS.lines "MODULES"
  let missing := listed.filter fun m ↦ (env.getModuleIdx? m.toName).isNone
  unless missing.isEmpty do
    throwError "{missing.size} module(s) are not loaded: {missing.toList.eraseDups}"
  for name in "ROOTS".splitOn " " do
    let root := name.toName
    let some i := env.getModuleIdx? root | throwError "{root} is not loaded"
    let tier := env.header.moduleData[i]!.imports.filterMap fun m ↦
      if m.module.getRoot ∈ [`FourierMukai, `FourierMukaiExamples] && !m.module.isAtomic then
        env.getModuleIdx? m.module
      else none
    let decls : Nat := env.constants.map₁.fold (init := 0) fun n d _ ↦
      if (env.getModuleIdxFor? d).any tier.contains then n + 1 else n
    if decls == 0 then throwError "{root}: there is nothing to lint"
    logInfo m!"{root}: {tier.size} modules, {decls} declarations"
LEAN
sed -i "s|MODULES|$tmp/modules|; s|ROOTS|${ROOTS[*]}|; s|^IMPORTS\$|$(printf 'import %s\\n' "${ROOTS[@]}")|" "$tmp/LintTiers.lean"
lake env lean -R "$tmp" -o "$O" "$tmp/LintTiers.lean" | sed 's/^[^ ]*LintTiers\.lean:[0-9:]* //' \
  || exit 1
S=0
lake build batteries/runLinter > "$tmp/build" 2>&1 || { cat "$tmp/build"; exit 1; }
lake env .lake/packages/batteries/.lake/build/bin/runLinter --no-build "${UPDATE[@]}" FourierMukai.LintTiers \
  || S=1
if [ ${#ROOTS[@]} -eq 4 ]; then
  lake env .lake/packages/batteries/.lake/build/bin/runLinter --no-build FourierMukaiExamples || S=1
fi
exit $S
