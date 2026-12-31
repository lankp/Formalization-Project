#!/usr/bin/env bash
# Mathlib's text linters (`lint-style`) on every Lean file of the repository
# not taken from AxiomMath: the three tiers and the files of test/ and
# preprints/, with the exceptions of scripts/nolints-style.txt.
#
#   scripts/lint_style.sh
#
# `lint-style M` reads the files of the modules that `M` imports and whose name begins with the
# first component of one of its arguments.  A module `LintStyleFolders` in a temporary directory
# imports every module here, and one module for each first component is an argument too.  Nothing of
# the library is built.  A folder without a module is an error.  Exit status: 0 if there is no
# finding, 1 otherwise.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

tmp=$(mktemp -d); trap 'rm -rf -- "$tmp"' EXIT
N=""
# The files taken from AxiomMath have a list of their own (scripts/check_taken.py).
grep -rlE --include='*.lean' '^(From|Added to) AxiomMath/Stacks \(' library > "$tmp/taken"
for d in library test preprints; do
  case $d in preprints) base=. ;; *) base=$d ;; esac
  find "$d" -name '*.lean' | grep -vxFf "$tmp/taken" | sort | sed "s|^library/lean/||; s|^$base/||; s/\.lean\$//; s|/|.|g" > "$tmp/$d"
  [ -s "$tmp/$d" ] || { echo "lint_style: no Lean file in $d/"; exit 1; }
  sed 's/^/import /' "$tmp/$d" >> "$tmp/LintStyleFolders.lean"
  N="$N, $d/ $(wc -l < "$tmp/$d")"
done
mapfile -t MODULES < <(sort -t. -u -k1,1 "$tmp/library" "$tmp/test" "$tmp/preprints")
lake build mathlib/lint-style > "$tmp/build" 2>&1 || { cat "$tmp/build"; exit 1; }
# The linters read the file of a module below the current folder, which is also Lake's workspace:
# links make a folder that has both source folders in its root.
mkdir "$tmp/tree"; ln -s "$PWD"/* "$PWD/.lake" "$PWD"/library/[A-Z]* "$PWD"/library/lean/* "$PWD"/test/* "$tmp/tree"
mv "$tmp/LintStyleFolders.lean" "$tmp/tree"; cd "$tmp/tree" || exit 1
LEAN_SRC_PATH=$PWD lake env .lake/packages/mathlib/.lake/build/bin/lint-style "${MODULES[@]}" LintStyleFolders > "$tmp/out" 2>&1; e=$?
# It reads what these modules import as well.  Its findings are lines `error: FILE:LINE: …`.
sed 's|^library/||' "$tmp/taken" > "$tmp/names"
awk -F: 'NR == FNR { taken[$0]; next } { f = $2; sub(/^ /, "", f) } $1 == "error" && f in taken { n++; next }
  $1 == "error" && $3 ~ /^[0-9]+$/ { bad = 1 } { print } END { print n + 0 > "'"$tmp/count"'"; exit bad }' \
  "$tmp/names" "$tmp/out" > "$tmp/ours" || { cat "$tmp/ours"; exit 1; }
[ $e -eq 0 ] || [ "$(cat "$tmp/count")" -gt 0 ] || { cat "$tmp/ours"; exit 1; }
echo "lint_style: no finding; files read: ${N#, }; $(cat "$tmp/count") finding(s) in AxiomMath's files"
