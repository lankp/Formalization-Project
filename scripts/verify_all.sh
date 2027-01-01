#!/usr/bin/env bash
# End-to-end verification of the repository: the seven steps of AGENTS.md
# ("Verification before anything is called proved") as one command.
#
#   scripts/verify_all.sh            the default targets and DerivedCategoriesAndAlgebraicGeometrySpaces, with the audits
#   scripts/verify_all.sh --full     also DerivedCategoriesAndAlgebraicGeometryFull (needs the full AxiomMath build: the
#                                    verifier)
#   scripts/verify_all.sh --full --pieces[=DIR]
#                                    the same, but the comparator's third tier is not run: its
#                                    verdicts are read from the records that
#                                    scripts/comparator_pieces.py has written in DIR
#                                    (.scratch/pieces) for this text; see "third tier" below
#   scripts/verify_all.sh --ci       the default targets only (DerivedCategoriesAndAlgebraicGeometry and its statement
#                                    check): what CI runs; DerivedCategoriesAndAlgebraicGeometrySpaces is too large for CI
#   scripts/verify_all.sh --clean    first remove this repository's build outputs (.lake/build)
#                                    and fetch Mathlib's cache, so that everything is rebuilt
#   scripts/verify_all.sh --help     this text
#
# Steps (one row each in the summary table):
#   1  build      `lake build`, `lake build DerivedCategoriesAndAlgebraicGeometrySpaces`, with --full
#                 `lake build DerivedCategoriesAndAlgebraicGeometryFull`
#   2  errors     no `error` line in any build, audit or statement-check output
#   2  gates      no new finding beyond the baselines (AGENTS.md, "Checks"):
#                 scripts/check_gates.py on the build logs (scripts/gates-baseline.txt),
#                 scripts/lint_tiers.sh (scripts/nolints.json) on the tiers built, with --ci on
#                 the first, and scripts/lint_style.sh on
#                 every Lean file (scripts/nolints-style.txt)
#   2  growth     scripts/check_growth.py and its --self-test: no `change`, local instance or other
#                 pattern it counts grows in a Lean file against origin/main, which is
#                 fetched if the clone, as in CI, does not have it
#   2  names      scripts/check_names.py and its --self-test: every name of the library written in
#                 full is declared in the file or in a module it imports (read off the text), and
#                 every declaration named in results/COVERAGE.md exists; with
#                 --clashes: no declaration has the full name of one of Mathlib or AxiomMath, in
#                 any of their files
#   2  texts      scripts/check_texts.py and its --self-test: the names, files and Stacks tags in
#                 docstrings and comments exist (scripts/texts-baseline.tsv)
#   3  axioms     every flattened `#print axioms` of test/Audit.lean,
#                 test/AuditSpaces.lean and of the statement checks (the
#                 DerivedCategoriesAndAlgebraicGeometryFull pins with --full) is within
#                 {propext, Classical.choice, Quot.sound}; no sorryAx
#   3  tests      with --full: the examples of the third tier in test/, which `lake test`
#                 does not build, compile without `sorry` (scripts/check_gates.py finds a file of
#                 test/ that nothing compiles)
#   3  sources    no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, or override of
#                 autoImplicit, relaxedAutoImplicit, maxSynthPendingDepth, outside comments and
#                 strings (scripts/verify_sources.py scan and its --self-test)
#   4  statements scripts/check_statements.sh (default, --spaces; --full with --full) and its
#                 --self-test
#   4  comparator `lake build preprints DerivedCategoriesAndAlgebraicGeometryComparator`, then Lake's comparator on every
#                 file of comparator/ (`lake comparator --config comparator/<KEY>.json`): each
#                 statement of preprints/<KEY>.lean is proved by the library, with the three
#                 axioms only.  Outside --ci also the second tier (`lake build preprintsSpaces
#                 DerivedCategoriesAndAlgebraicGeometryComparatorSpaces`, comparator/Spaces/<KEY>.json), and with --full
#                 the third (comparator/Full/), when the folder exists
#   4  third tier only with --pieces, in place of the runs on comparator/Full/: the statements and the
#                 solutions are built as above, scripts/check_challenge_terms.py finds nothing, and
#                 `scripts/comparator_pieces.py recorded` finds in DIR for each preprint a complete
#                 record, made from the same sources as the modules just built.  A preprint without
#                 one is NOT RUN, and then the whole run does not pass.  The last line names the
#                 preprints checked in pieces and those not run
#   4  pieces     the --self-test of scripts/comparator_pieces.py, which runs Lake's comparator in pieces:
#                 a small export is accepted, and a false proof in it is rejected; and of
#                 scripts/comparator_statements.py: a changed statement is found
#   4  vocabulary scripts/check_preprints.py and its --self-test: preprints/ imports only Mathlib,
#                 AxiomMath and Defs.lean files of its tier or below, which hold no theorem;
#                 lakefile.toml has the libraries of each tier present; comparator/ names the
#                 theorems of preprints/, tier by tier; every numbered result is stated in one
#                 tier or in preprints/<KEY>.todo
#   4  quotes     scripts/check_quotes.py and its --self-test: every paragraph `Source statement: …`
#                 of library/ and preprints/ that quotes a source whose TeX is in manuscripts/ has the printed text
#   5  tags       scripts/tags.py on the built libraries, and its --self-test: no unknown key, bad
#                 label, duplicate or unlabelled result, except one tagged in a library that is not
#                 loaded; with --full, which loads all, also 0 untagged (every numbered result of
#                 the sources' tables has its declaration with the statement as printed)
#   5  inputs     with --full: every `…Input`/`…Statement : Prop` of the three tiers is
#                 proved or listed as open (scripts/verify_sources.py inputs)
#   5  docs       scripts/check_docs.py (links, paths, counts, TODO.md up to date) and its
#                 --self-test
#
# Logs go to $LOGDIR (default: a fresh temporary directory).  With --full the summary is also
# written to results/VERIFICATION_RUN.md, with a section on the third tier of the comparator: run
# whole, not run, or read from the records in pieces, with their numbers and times.  Exit status:
# 0 if every step passes, 1 otherwise, 2 on a usage error or if bubblewrap (`bwrap`), which the
# comparator needs, is missing.
#
# With --full it runs for hours, and an interrupted run starts again from the beginning: start it
# apart from the terminal, as the first lines of its output show.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

usage() { sed -n '2,/^set -uo/p' "$0" | sed '$d' | sed 's/^# \{0,1\}//'; }
FULL=0; CI=0; CLEAN=0; PIECES=
for a in "$@"; do
  case "$a" in
    --full) FULL=1 ;;
    --ci) CI=1 ;;
    --pieces) PIECES=.scratch/pieces ;;
    --pieces=?*) PIECES=${a#--pieces=} ;;
    --clean) CLEAN=1 ;;
    -h|--help) usage; exit 0 ;;
    *) echo "verify_all: unknown option $a" >&2; usage >&2; exit 2 ;;
  esac
done
if [ $FULL = 1 ] && [ $CI = 1 ]; then echo "verify_all: --full and --ci exclude each other" >&2; exit 2; fi
if [ -n "$PIECES" ] && [ $FULL = 0 ]; then echo "verify_all: --pieces goes with --full" >&2; exit 2; fi
if ! command -v bwrap > /dev/null; then
  echo "verify_all: Lake's comparator needs bubblewrap, which is not installed; on Debian and Ubuntu:" >&2
  echo "  sudo apt-get update && sudo apt-get install -y bubblewrap" >&2
  exit 2
fi
if [ $FULL = 1 ]; then
  echo "verify_all: this takes hours and cannot be resumed; to run it apart from the terminal:"
  echo "  LOGDIR=<folder> nohup setsid $0 $* > <file> 2>&1 < /dev/null &"
fi
MODE="$([ $FULL = 1 ] && echo full || ([ $CI = 1 ] && echo ci || echo default))"
LOGDIR="${LOGDIR:-$(mktemp -d)}"; mkdir -p "$LOGDIR"; rm -f "$LOGDIR/third-tier.md"
OK='(propext|Classical\.choice|Quot\.sound)'
ROWS=(); FAILED=0
row() { ROWS+=("$1|$2|$3|$4"); [ "$3" = PASS ] || FAILED=1; echo "== $1 $2: $3 — $4"; }
# Error lines of Lake (`error: …`) and of Lean (`file:l:c: error: …`).
errors() { grep -cE '^error|^[^ ]+:[0-9]+:[0-9]+: error' "$1"; }
# Flattened `#print axioms` lines: one "'decl' depends on axioms: [...]" per line.
axiom_lines() { tr '\n' ' ' < "$1" | grep -oE "'[^[]+' depends on axioms: \[[^]]*\]"; }
bad_axioms() { axiom_lines "$1" | grep -vE "\[$OK(, *$OK)*\]$" | wc -l; }

COMMIT=$(git rev-parse HEAD); DIRTY=$(git status --porcelain --untracked-files=no | wc -l)
echo "verify_all ($MODE): commit ${COMMIT:0:7}, $DIRTY modified tracked file(s), logs in $LOGDIR"
{
  echo "commit $COMMIT (tracked files modified: $DIRTY)"
  echo "date $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "lean-toolchain $(cat lean-toolchain)"; lean --version; lake --version
  python3 -c 'import json; [print(p["name"], p.get("rev", "path " + p.get("dir", ""))) for p in json.load(open("lake-manifest.json"))["packages"]]'
} > "$LOGDIR/revisions.txt" 2>&1

# 1. Build.
if [ $CLEAN = 1 ]; then
  rm -rf .lake/build
  lake exe cache get > "$LOGDIR/cache.log" 2>&1
fi
BUILDS=("default:" "Spaces:DerivedCategoriesAndAlgebraicGeometrySpaces" "Full:DerivedCategoriesAndAlgebraicGeometryFull TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples")
S=PASS; N=""; LOGS=()
# The `.setup.json` files of built modules are large (20 GB for the three tiers) and not needed
# once the module is built: delete them while a build runs, as scripts/axiommath/build.sh does.
prune() { local d f m; for d in .lake/build; do [ -d "$d/ir" ] || continue
  find "$d/ir" -name '*.setup.json' -mmin +2 | while read -r f; do
    m=${f#"$d/ir/"}; m=${m%.setup.json}; [ -f "$d/lib/lean/$m.olean" ] && rm -f "$f"; done; done; }
for b in "${BUILDS[@]}"; do
  name=${b%%:*}; targets=${b#*:}
  [ "$name" = Spaces ] && [ $CI = 1 ] && continue
  [ "$name" = Full ] && [ $FULL = 0 ] && continue
  log="$LOGDIR/build-$name.log"; LOGS+=("$log")
  # shellcheck disable=SC2086
  ( while true; do prune; sleep 120; done ) & pruner=$!
  lake build $targets > "$log" 2>&1; e=$?
  kill "$pruner" 2>/dev/null; wait "$pruner" 2>/dev/null
  [ $e -ne 0 ] && S=FAIL
  jobs=$(grep -oE '[0-9]+ jobs' "$log" | tail -1)
  N="$N${N:+; }lake build${targets:+ $targets}: exit $e, ${jobs:-no job count}"
done
row 1 build $S "$N"

# 4 (before 3, whose axiom check reads its outputs). Statement checks.
S=PASS; N=""; MODES=("" --spaces --full)
scripts/check_statements.sh --self-test > "$LOGDIR/statements-self-test.txt" 2>&1 || { S=FAIL; N="self-test: FAIL"; }
for m in "${MODES[@]}"; do
  [ "$m" = --spaces ] && [ $CI = 1 ] && continue
  [ "$m" = --full ] && [ $FULL = 0 ] && continue
  log="$LOGDIR/statements${m:-}.log"; LOGS+=("$log")
  if TMPDIR="$LOGDIR" scripts/check_statements.sh $m > "$log" 2>&1; then r=identical
  else S=FAIL; r=DIFFERS; fi
  N="$N${N:+; }${m:-default}: $r"
done
ROW4=("$S" "$N")

# 3. Axioms of the audits and of the statement checks.
AUDITS=(test/Audit.lean test/AuditToric.lean); [ $CI = 0 ] && AUDITS+=(test/AuditSpaces.lean); [ $FULL = 1 ] && AUDITS+=(test/AuditFull.lean test/AuditFullCoherent.lean test/AuditFullCompleteIntersection.lean test/AuditFullCounterexamples.lean test/AuditFullDerivedEquivalence.lean test/AuditFullDirectImage.lean test/AuditFullDivisors.lean test/AuditFullDuality.lean test/AuditFullExamples.lean test/AuditFullInvariants.lean test/AuditFullKernels.lean test/AuditFullLocalAlgebra.lean test/AuditFullSchemes.lean test/AuditFullSingularity.lean test/AuditFullToric.lean test/AuditExamples.lean)
S=PASS; N=""; TOTAL=0
for f in "${AUDITS[@]}"; do
  out="$LOGDIR/audit-$(basename "$f" .lean).out"; LOGS+=("$out")
  # An audit may import modules taken from AxiomMath that no root file needs: build them first.
  deps=$(sed -nE 's/^(public )?(meta )?import (all )?(\S+)$/\4/p' "$f" | grep -xFf <(grep -rlE --include='*.lean' '^(From|Added to) AxiomMath/Stacks \(' library | sed 's|^library/||; s/\.lean$//; s|/|.|g'))
  if [ -n "$deps" ]; then
    lake build $deps > "$LOGDIR/audit-imports-$(basename "$f" .lean).log" 2>&1 || S=FAIL
  fi
  lake env lean "$f" > "$out" 2>&1 || S=FAIL
done
for out in "$LOGDIR"/audit-*.out "$LOGDIR"/statement-check-*.out; do
  [ -f "$out" ] || continue
  n=$(axiom_lines "$out" | wc -l); b=$(bad_axioms "$out"); s=$(grep -c sorryAx "$out")
  [ "$n" -eq 0 ] || [ "$b" -ne 0 ] || [ "$s" -ne 0 ] && S=FAIL
  TOTAL=$((TOTAL + n))
  FILES3=$((${FILES3:-0} + 1))
  [ "$n" -ne 0 ] && [ "$b" -eq 0 ] && [ "$s" -eq 0 ] || N="$N; $(basename "$out" .out): $n declarations, $b outside the three axioms, $s sorryAx"
done
ROW3=("$S" "$TOTAL declarations in ${FILES3:-0} audits and statement checks$N")
S=PASS; N=""
if [ $FULL = 1 ]; then
  for f in test/LocalCompleteIntersection.lean; do
    out="$LOGDIR/test-$(basename "$f" .lean).log"; LOGS+=("$out")
    # `lake lean` first builds the imports, and compiles with the options of lakefile.toml.
    if lake lean "$f" > "$out" 2>&1 && ! grep -qE 'declaration uses|sorryAx' "$out"; then r=compiled
    else S=FAIL; r=FAIL; fi
    N="$N${N:+; }$(basename "$f"): $r"
  done
fi
ROWT=("$S" "$N")

# 2. Errors anywhere.
E=0; for l in "${LOGS[@]}" "$LOGDIR"/statement-check-*.out; do
  [ -f "$l" ] && E=$((E + $(errors "$l")))
done
row 2 errors "$([ $E -eq 0 ] && echo PASS || echo FAIL)" "$E error line(s) in ${#LOGS[@]} log(s)"
GLOGS=(); for l in "$LOGDIR"/build-*.log; do GLOGS+=(--log "$l"); done
S=PASS
python3 -I -B scripts/check_gates.py --self-test > "$LOGDIR/gates-self-test.txt" 2>&1 || S=FAIL
python3 -I -B scripts/check_gates.py "${GLOGS[@]}" > "$LOGDIR/gates.txt" 2>&1 || S=FAIL
N="$(tail -1 "$LOGDIR/gates.txt")"
scripts/lint_tiers.sh --first > "$LOGDIR/runLinter.txt" 2>&1 && r=pass || { S=FAIL; r=FAIL; }
N="$N; runLinter: $r"
if [ $CI = 0 ]; then
  scripts/lint_tiers.sh $([ $FULL = 1 ] || echo --spaces) > "$LOGDIR/lint-tiers.txt" 2>&1 && r=pass || { S=FAIL; r=FAIL; }
  N="$N; lint_tiers: $r ($(grep -oE '[0-9]+ declarations' "$LOGDIR/lint-tiers.txt" | paste -sd+ | sed 's/ declarations//g; s/+/ + /g') declarations)"
fi
scripts/lint_style.sh > "$LOGDIR/lint-style.txt" 2>&1 && r=pass || { S=FAIL; r=FAIL; }
row 2 gates $S "$N; lint_style: $r"
S=PASS
python3 -I -B scripts/check_taken.py --self-test > "$LOGDIR/taken.txt" 2>&1 || S=FAIL
python3 -I -B scripts/check_taken.py >> "$LOGDIR/taken.txt" 2>&1 || S=FAIL
row 2 "findings by file" $S "$(tail -1 "$LOGDIR/taken.txt")"
S=PASS
python3 -I -B scripts/check_growth.py --self-test > "$LOGDIR/growth.txt" 2>&1 || S=FAIL
git rev-parse -q --verify origin/main > /dev/null || git fetch -q --depth=1 origin main:refs/remotes/origin/main >> "$LOGDIR/growth.txt" 2>&1 || S=FAIL
python3 -I -B scripts/check_growth.py --list >> "$LOGDIR/growth.txt" 2>&1 || S=FAIL
row 2 growth $S "$(tail -1 "$LOGDIR/growth.txt")"
S=PASS
python3 -I -B scripts/check_names.py --self-test > "$LOGDIR/names.txt" 2>&1 || S=FAIL
python3 -I -B scripts/check_names.py >> "$LOGDIR/names.txt" 2>&1 || S=FAIL
python3 -I -B scripts/check_names.py --clashes > "$LOGDIR/names-clashes.txt" 2>&1 || S=FAIL
row 2 names $S "$(head -1 "$LOGDIR/names.txt"); $(tail -1 "$LOGDIR/names.txt"); $(tail -1 "$LOGDIR/names-clashes.txt")"
S=PASS
python3 -I -B scripts/check_texts.py --self-test > "$LOGDIR/texts.txt" 2>&1 || S=FAIL
python3 -I -B scripts/check_texts.py >> "$LOGDIR/texts.txt" 2>&1 || S=FAIL
row 2 texts $S "$(head -1 "$LOGDIR/texts.txt"); $(tail -1 "$LOGDIR/texts.txt")"
row 3 axioms "${ROW3[0]}" "${ROW3[1]}"
[ $FULL = 0 ] || row 3 tests "${ROWT[0]}" "${ROWT[1]}"
S=PASS
python3 -I -B scripts/verify_sources.py --self-test > "$LOGDIR/sources-scan.txt" 2>&1 || S=FAIL
SELF=$(tail -1 "$LOGDIR/sources-scan.txt")
python3 -I -B scripts/verify_sources.py scan >> "$LOGDIR/sources-scan.txt" 2>&1 || S=FAIL
row 3 sources $S "$SELF; $(tail -1 "$LOGDIR/sources-scan.txt")"
row 4 statements "${ROW4[0]}" "${ROW4[1]}"
S=PASS; N=""
lake build preprints DerivedCategoriesAndAlgebraicGeometryComparator > "$LOGDIR/comparator-build.log" 2>&1 || S=FAIL
E=$(errors "$LOGDIR/comparator-build.log")
N="lake build preprints DerivedCategoriesAndAlgebraicGeometryComparator: $E error line(s)"
[ "$E" -ne 0 ] && S=FAIL
CONFIGS=(comparator/*.json)
# The tiers: comparator/Spaces/ outside --ci, comparator/Full/ with --full; each tier's
# challenges and solutions are built by name first.
for tier in Spaces Full; do
  [ "$tier" = Spaces ] && [ $CI = 1 ] && continue
  [ "$tier" = Full ] && [ $FULL = 0 ] && continue
  [ -d "comparator/$tier" ] || continue
  log="$LOGDIR/comparator-build-$tier.log"
  lake build "preprints$tier" "DerivedCategoriesAndAlgebraicGeometryComparator$tier" > "$log" 2>&1 || S=FAIL
  E=$(errors "$log")
  N="$N; lake build preprints$tier DerivedCategoriesAndAlgebraicGeometryComparator$tier: $E error line(s)"
  [ "$E" -ne 0 ] && S=FAIL
  [ "$tier" = Full ] && [ -n "$PIECES" ] || CONFIGS+=(comparator/$tier/*.json)
done
for c in "${CONFIGS[@]}"; do
  out="$LOGDIR/comparator-$(echo "${c#comparator/}" | tr / -  | sed 's/\.json$//').log"
  lake comparator --config "$c" > "$out" 2>&1; e=$?
  [ $e -ne 0 ] && S=FAIL
  N="$N; $c: $([ $e -eq 0 ] && echo accepted || echo "exit $e")"
done
row 4 comparator $S "$N"
RESULT=
if [ -n "$PIECES" ]; then
  S=PASS; THIRD=(comparator/Full/*.json); log="$LOGDIR/third-tier.txt"
  python3 -I -B scripts/comparator_pieces.py recorded "$PIECES" "${THIRD[@]}" \
    --section "$LOGDIR/third-tier.md" > "$log" 2>&1 || S="NOT RUN"
  python3 -I -B scripts/check_challenge_terms.py "${THIRD[@]}" > "$LOGDIR/challenge-terms.txt" 2>&1 && r="no difference" \
    || { S=FAIL; r=FAIL; }
  N="check_challenge_terms: $r"; DONE=; OPEN=
  for c in "${THIRD[@]}"; do
    v=$(grep -F "$c: " "$log" | grep -E ': (accepted in pieces|NOT RUN)' | tail -1); v=${v#"$c: "}
    case "$v" in
      "accepted in pieces"*) DONE="$DONE $(basename "$c" .json)" ;;
      *) OPEN="$OPEN $(basename "$c" .json)"; [ "$S" = FAIL ] || S="NOT RUN"; N="$N; $c: ${v:-NOT RUN: no verdict}" ;;
    esac
  done
  row 4 "third tier" "$S" "$N${DONE:+; accepted in pieces:$DONE}"
  RESULT="; third tier of the comparator: checked in pieces:${DONE:- none}${OPEN:+; NOT RUN:$OPEN}"
fi
S=PASS
python3 -I -B scripts/comparator_statements.py --self-test > "$LOGDIR/pieces.txt" 2>&1 || S=FAIL
python3 -I -B scripts/comparator_pieces.py --self-test >> "$LOGDIR/pieces.txt" 2>&1 || S=FAIL
row 4 pieces $S "$(tail -1 "$LOGDIR/pieces.txt")"
S=PASS
python3 -I -B scripts/check_preprints.py --self-test > "$LOGDIR/preprints.txt" 2>&1 || S=FAIL
python3 -I -B scripts/check_preprints.py >> "$LOGDIR/preprints.txt" 2>&1 || S=FAIL
row 4 vocabulary $S "$(head -1 "$LOGDIR/preprints.txt"); $(tail -1 "$LOGDIR/preprints.txt")"

S=PASS
python3 -I -B scripts/check_quotes.py --self-test > "$LOGDIR/quotes.txt" 2>&1 || S=FAIL
SELF=$(tail -1 "$LOGDIR/quotes.txt")
python3 -I -B scripts/check_quotes.py >> "$LOGDIR/quotes.txt" 2>&1 || S=FAIL
row 4 quotes $S "$SELF; $(tail -1 "$LOGDIR/quotes.txt")"

# 5. Tags, inputs, documents.
LIBS=DerivedCategoriesAndAlgebraicGeometry; [ $CI = 0 ] && LIBS=$LIBS,DerivedCategoriesAndAlgebraicGeometrySpaces; [ $FULL = 1 ] && LIBS=$LIBS,DerivedCategoriesAndAlgebraicGeometryFull
python3 -I -B scripts/tags.py --libs "$LIBS" > "$LOGDIR/tags.txt" 2>&1; e=$?
SUMMARY=$(grep '^tags:' "$LOGDIR/tags.txt" | tail -1)
count() { echo "$SUMMARY" | grep -oE "[0-9]+ $1" | grep -oE '^[0-9]+'; }
if [ -z "$SUMMARY" ]; then S=FAIL; SUMMARY="$(tail -1 "$LOGDIR/tags.txt")"
elif [ $FULL = 1 ]; then [ $e -eq 0 ] && S=PASS || S=FAIL
else
  S=PASS
  for k in "unknown key" "bad label" duplicate unlabelled; do [ "$(count "$k")" != 0 ] && S=FAIL; done
  SUMMARY="$SUMMARY (untagged: the results proved in libraries not built here)"
fi
python3 -I -B scripts/tags.py --self-test > "$LOGDIR/tags-self-test.txt" 2>&1 || S=FAIL
row 5 tags $S "$(tail -1 "$LOGDIR/tags-self-test.txt"); ${SUMMARY#tags: }"
if [ $FULL = 1 ]; then
  python3 -I -B scripts/verify_sources.py inputs > "$LOGDIR/inputs.txt" 2>&1 && S=PASS || S=FAIL
  row 5 inputs $S "$(tail -1 "$LOGDIR/inputs.txt")$(sed -n '/^## open/,$s/^  /; /p' "$LOGDIR/inputs.txt" | tr -d '\n|')"
fi
S=PASS
python3 -I -B scripts/check_docs.py --self-test > "$LOGDIR/docs.txt" 2>&1 || S=FAIL
SELF=$(tail -1 "$LOGDIR/docs.txt")
python3 -I -B scripts/check_docs.py >> "$LOGDIR/docs.txt" 2>&1 || S=FAIL
row 5 docs $S "$SELF; $(tail -1 "$LOGDIR/docs.txt")"

# Summary.
table() {
  echo "| step | check | result | counts |"
  echo "|---|---|---|---|"
  for r in "${ROWS[@]}"; do IFS='|' read -r a b c d <<< "$r"; echo "| $a | $b | $c | $d |"; done
}
echo; table
if [ $FULL = 1 ]; then
  {
    echo "# Verification run"
    echo
    echo "Written by \`scripts/verify_all.sh --full\`; do not edit by hand."
    echo "Procedure: [\`VERIFICATION.md\`](VERIFICATION.md)."
    echo
    echo "Commit \`$COMMIT\`, $(grep '^date' "$LOGDIR/revisions.txt" | cut -d' ' -f2)."
    echo
    table
    echo
    echo "## Versions"
    echo; echo '```'; cat "$LOGDIR/revisions.txt"; echo '```'
    echo
    if [ -s "$LOGDIR/third-tier.md" ]; then cat "$LOGDIR/third-tier.md"
    elif [ -n "$PIECES" ]; then
      echo "## Third tier of the comparator"
      echo; echo "Not run: no verdict could be read from the records of the checks in pieces."
    elif [ -d comparator/Full ]; then
      echo "## Third tier of the comparator"
      echo; echo "Run whole: each configuration of \`comparator/Full/\` in one run of Lake's comparator, with the"
      echo "verdict in the row \"comparator\" above."
    else
      echo "## Third tier of the comparator"
      echo; echo "Not run: there is no \`comparator/Full/\`."
    fi
  } > results/VERIFICATION_RUN.md
fi
echo
echo "verify_all ($MODE): $([ $FAILED = 0 ] && echo PASS || echo FAIL)$RESULT; logs in $LOGDIR"
exit $FAILED
