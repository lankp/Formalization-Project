#!/usr/bin/env bash
# Build AxiomMath/Stacks modules, keeping the disk small.
#
#   scripts/axiommath/build.sh <workspace> <log file> <Module.Name>...
#
# Runs `lake build <modules>` in <workspace>, writing the log, and every two minutes deletes the
# `.setup.json` files of modules already built (they are large and not needed afterwards).  In
# this repository <workspace> is the repository root (`.`): Lake builds AxiomMath's modules into
# `StacksProject/.lake/build` with the root's Mathlib, while a build inside `StacksProject/`
# would fetch a second Mathlib.
# The log ends with `exit=<status>`.  Memory: `StacksFrontier.RingTheory.MilnorPatching.Relative`
# peaks near 13.6 GB; on a 16 GB machine enable swap first and run no other heavy build.
# Run detached: `nohup setsid scripts/axiommath/build.sh ... > /dev/null 2>&1 < /dev/null &`.
set -u
dir="$1"; log="$2"; shift 2
export PATH="$HOME/.elan/bin:$PATH"
cd "$dir" || exit 2
prune() { local d f m; for d in StacksProject/.lake/build .lake/build; do [ -d "$d/ir" ] || continue
  find "$d/ir" -name '*.setup.json' -mmin +2 | while read -r f; do
    m=${f#"$d/ir/"}; m=${m%.setup.json}; [ -f "$d/lib/lean/$m.olean" ] && rm -f "$f"; done; done; }
( while true; do prune; sleep 120; done ) & pruner=$!
echo "== start $(date -u +%FT%H:%MZ)" > "$log"
lake build "$@" >> "$log" 2>&1
status=$?
kill "$pruner"; prune
echo "exit=$status $(date -u +%FT%H:%MZ)" >> "$log"
exit "$status"
