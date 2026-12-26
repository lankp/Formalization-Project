#!/usr/bin/env bash
# Mathlib's text linters (`lint-style`) on every Lean file of the repository outside
# StacksProject/: the three tiers and the files of FourierMukaiTest/, FourierMukaiExamples/ and
# Preprints/, with the exceptions of scripts/nolints-style.txt.
#
#   scripts/lint_style.sh
#
# `lake exe lint-style M` reads the files of the modules that `M` imports and whose name begins
# with the first component of one of its arguments.  The folders without a root file get one here,
# `LintStyleFolders` in a temporary directory, and one module of each folder is an argument too, for
# its first component.  Nothing of the library is built.  A tier or folder without a module is an
# error.  Exit status: 0 if there is no finding, 1 otherwise.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

tmp=$(mktemp -d); trap 'rm -rf -- "$tmp"' EXIT
MODULES=(); N=""
for r in FourierMukai FourierMukaiSpaces FourierMukaiFull; do
  n=$(grep -cE '^(public )?import FourierMukai\.' "$r.lean")
  [ "$n" -gt 0 ] || { echo "lint_style: $r.lean imports no module"; exit 1; }
  MODULES+=("$r"); N="$N, $r $n"
done
for d in FourierMukaiTest FourierMukaiExamples Preprints; do
  [ -d "$d" ] || continue
  find "$d" -name '*.lean' | sort | sed 's/\.lean$//; s|/|.|g' > "$tmp/$d"
  [ -s "$tmp/$d" ] || { echo "lint_style: no Lean file in $d/"; exit 1; }
  sed 's/^/import /' "$tmp/$d" >> "$tmp/LintStyleFolders.lean"
  MODULES+=("$(head -1 "$tmp/$d")"); N="$N, $d/ $(wc -l < "$tmp/$d")"
done
MODULES+=(LintStyleFolders)
lake build mathlib/lint-style > "$tmp/build" 2>&1 || { cat "$tmp/build"; exit 1; }
LEAN_SRC_PATH="$tmp" lake env .lake/packages/mathlib/.lake/build/bin/lint-style "${MODULES[@]}" || exit 1
echo "lint_style: no finding; files read: ${N#, }"
