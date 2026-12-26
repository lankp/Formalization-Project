# Agent Guidelines for FourierMukai

The rules every session in this repository follows (`CLAUDE.md` points here).  `README.md` is the
summary.  In the private working repository, `coordination/` organizes the work; a worker follows
`coordination/WORKERS.md` and its brief.  If two documents disagree, fix the outdated one and say
so in the commit message.  Code comments citing "`CLAUDE.md`" with a numbered rule, principle or
step refer to the numbered lists below.

## Mathematical Fidelity

**The preprints are the source of truth**: the maintainer's preprints registered in
`sources.toml`, in the authors' current versions in `manuscripts/<KEY>/main.tex`, with everything
their proofs need.  A manuscript is correct as stated: a Lean rendering that turns out false or
vacuous is refuted in the tree and does not show the manuscript wrong.  Never weaken a definition
or a statement to ease a proof; a proof that needs a stronger hypothesis than the manuscript has
the wrong strategy.

**The proofs are the manuscripts' proofs.**  The Lean proof of a result follows the printed
proof: the same steps, in the same order of ideas, through the same intermediate statements and
cited results.  Convenience and length are no reasons for another route, and nobody is asked
for leave to take one.  Where a printed step leaves an argument out or cannot stand as written,
the session supplies what is missing, keeping every other printed step, and records it in the
working repository (principle 3).

**A step the libraries have is not proved again.**  Where a printed step, or a result the print
cites, is a theorem of Mathlib or AxiomMath, the Lean proof uses that theorem by its name; the
docstring names it.

1. **Waves target direct tasks.**  A task is a named list of results or directories with the
   files it may touch; its brief fixes the exact target statements and what counts as done.  No
   open-ended tasks: a blocked task reports the precise obstacle at once and takes the next item.
2. **Nothing is assumed except Mathlib and AxiomMath.**  What a proof needs beyond them is
   formalized here, citing its source in the docstring, and listed in `results/LITERATURE.md`
   when it comes from the literature.
3. **Fill and record.**  An unclear step is worked out and written, not replaced.  What a
   session supplies beyond the print is reported to the orchestrator, who records it for the
   maintainer; the work does not wait for an answer.
4. **Decide effectively and efficiently.**  Route work to the session that has the right build;
   formalize the printed proof in the most direct way; report a dead end quickly.
5. **Clean code and architecture.**  One directory per subject, small modules, no duplicated
   definitions, no dead code, no scratch files; duplication found is refactored.
6. **Write for a reader.**  Every result of a source keeps its tag; docstrings read as
   mathematics; names are descriptive; `results/COVERAGE.md` maps results to declarations
   exactly.  The code could be offered to Mathlib or AxiomMath as it stands.
7. **Generality.**  Each result is stated in the generality that fits the library (Mathlib's
   practice: weakest natural hypotheses, general setting, Mathlib's normal forms).  The tagged
   declaration is that statement when it implies the printed one, else a corollary next to it.
   Generalize only as far as the library uses or as comes for free; a generalization that does
   not come for free is a row of `results/TODO.md`.

## Hard Rules

1. **No `sorry`, no `axiom`.**  Unfinished proofs are not committed; an open target is a row of
   `results/COVERAGE.md`.  (`Preprints/` holds the comparator's statements, with `sorry` by
   design; no library imports it.)
2. **Nothing is assumed** beyond Mathlib and AxiomMath.  No theorem is a hypothesis: no `…Input`
   or `…Statement` premise, no result of a paper as a premise.  A result is used by its name.
3. **Every numbered result of a formalized manuscript is proved** by a tagged declaration in the
   file of its subject whose statement implies the printed one; its docstring says how the two
   relate when they differ.  The proof follows the printed one ("Mathematical Fidelity").  A
   weaker or false rendering is not accepted: the missing mathematics is formalized, and
   meanwhile the result is a row of `results/TODO.md`.
4. **Pinned statements change only with the orchestrator.**  `results/statement-baseline*.txt`
   are re-recorded only by the orchestrator (after `scripts/check_renames.py` for a renaming), or
   by the verifier for additions only.  The baselines of the checks likewise, and only shrink.
5. **Mathlib first, then AxiomMath** (`StacksCore`, then `StacksFrontier`); the docstring says
   which.  Never redefine what either has, and never define a notion twice here.
6. **These guidelines are followed** by all new and changed code; the checks block a merge on
   any new finding.
7. **Never write under `.github/workflows/`**: change `ci/ci.yml` and say so in the commit; the
   maintainer installs it.
8. **AxiomMath's files are edited only to correct them.**  A file of `StacksProject/` changes
   only in a task whose brief names it, to make a definition or statement say what the Stacks
   Project says, with the repairs its dependents need.  Each change is a row of
   `results/AXIOMMATH_EDITS.md`; merges of `upstream`, done only by the orchestrator, keep it
   until upstream has it.
   Two other changes are allowed, each only after the maintainer has been asked about that very
   change and has agreed: a definition rewritten to a value equal by `rfl`, so that the kernel can
   check it, and a proof replaced by a correct one that the kernel checks faster, the statement
   unchanged.  Each is a row too.
9. **No secrets.**  No token, key or password, and nothing about the maintainer's accounts, is
   committed.

## Commit Provenance

- Commit messages describe what happened and why.
- An AI-assisted commit carries the session's model in a `Co-Authored-By:` trailer, as the
  session's instructions give it, and the session link where there is one; each contributing AI
  system has its trailer.
- `main` only moves forward: no force-push, no rewriting of pushed history.

## Build & Lint Workflow

Lean and Mathlib `v4.35.0`, AxiomMath's (`StacksProject/lean-toolchain`,
`StacksProject/lake-manifest.json`).  Every command runs at the repository root.

```bash
scripts/setup.sh                        # toolchain, swap, vm.max_map_count, Mathlib's cache
lake build                              # FourierMukai: the modules on Mathlib alone
lake build FourierMukaiSpaces           # ~6 700 AxiomMath modules, more than an hour the first time
lake build FourierMukaiFull             # the whole library: ~24 700 AxiomMath modules, ~17 h, 16 GB + 16 GB swap
lake exe runLinter                      # declaration linters, first tier (scripts/nolints.json)
scripts/lint_tiers.sh                   # the same on all three tiers (--spaces: on two)
scripts/lint_style.sh                   # text linters on every Lean file (needs no build)
python3 scripts/check_gates.py          # the other gates (scripts/gates-baseline.txt)
lake test                               # FourierMukaiTest
scripts/check_statements.sh             # pinned statements (also --spaces, --full)
scripts/verify_all.sh                   # the mechanical checks end to end (--full on the full build)
```

- Mathlib comes from the cache, never from source.  Read the warnings, not just the exit code.
- One heavy build at a time per container.  A build of more than a few minutes runs detached:
  `scripts/axiommath/resume_build.sh start <Target>…`, then `… wait` once per turn until it ends
  (it restarts a build cut off by a container restart).
- `scripts/setup.sh status` reports toolchain, memory, disk and the recorded build;
  `python3 -I scripts/axiommath/built.py StacksProject <Module>` lists what a target still needs.
- Lake's Reservoir lookup is refused by the session proxy: requirements name their git URL, and
  manifests are edited by hand (`coordination/ORCHESTRATOR.md`, "Updates of AxiomMath").

## Tactic Selection

- **`lia`** for linear arithmetic over `ℕ`, `ℤ`, `Fin` in new code, not `omega`.
- **`grind`** is expensive in category-theoretic contexts and not for arithmetic goals.
- **`linarith`** over ordered fields.
- **`push Not`**, not `push_neg` (deprecated) or `by_contra!`, which calls it.
- Terminal `simp` is not squeezed; a non-terminal `simp` is `simp only [...]`.  No `erw`, and no
  `rfl` after `simp` or `rw` to force unfolding: add the missing API lemma.

## No Elaboration Hacks

- Slow proofs are diagnosed with the profiler (`set_option trace.profiler true in`, with
  `trace.profiler.useHeartbeats true` and `trace.profiler.threshold 5000`; `set_option diagnostics
  true in` for unfolding and instances), never guessed; the options are removed before commit.
- No new `set_option maxHeartbeats`: a bump that cannot be removed has an unfound cause.  An
  existing override keeps the comment saying why.
- No `field := ?_` splits to force elaboration, no blind tactic substitutions.
- No `set_option` overriding `autoImplicit`, `relaxedAutoImplicit` or `maxSynthPendingDepth`.
- No new `set_option backward.…` or `allowUnsafeReducibility`; their number only falls.
- No `sorry`, `axiom`, `admit`, `native_decide` or `unsafe`.

## Naming & API Design

Names describe mathematical content, not provenance: `isOpen_fmLocus`, not `theorem_1_2`.
Mathlib's naming conventions apply (<https://mathlib.org/contribute/naming.html>):

- theorems `snake_case`; `Prop`s and `Type`s `UpperCamelCase`; other terms `lowerCamelCase`; an
  `UpperCamelCase` name inside a `snake_case` one in `lowerCamelCase`; acronyms as a group;
- a function is named like its value; a theorem after its statement, conclusion first,
  hypotheses after `_of_`, with Mathlib's abbreviations;
- predicates are prefixes, except Mathlib's suffix predicates (`_injective`, `_mono`, …);
  structural lemmas as in Mathlib (`ext`, `ext_iff`, `_inj`, `induction_on`); `Prop`-valued
  assumptions are classes or definitions named `IsFoo`;
- no name carries a result number, paper, tag, task or status (`lemma_9_1`, `…M1`,
  `…Statement`, `…Input`, `…_holds`, `…_unconditional`, `…Paper`); a tag is an attribute.

Before renaming public API, look at Mathlib's nearest precedents.  A renamed declaration keeps no
deprecated alias; renames go through a table and `scripts/apply_renames.py`.

**Namespaces.**  `FourierMukai/ForMathlib/` holds declarations that use none of the library's
notions and whose first explicit argument is a Mathlib type `T`: they live in `T`'s namespace (or
Mathlib's namespace for the subject).  `FourierMukai/ForStacks/` likewise for AxiomMath types.
The rest is in `FourierMukai.<Subject>`, after the top-level directory; the API of a structure,
class or inductive `S` defined there is in `FourierMukai.<Subject>.S`.  No name may exist in
Mathlib or AxiomMath already, and no namespace is named after a source, except in `Preprints/`
and the comparator's solutions, where the namespace is the key of the preprint.

**Statements and definitions.**

- **No theorem as a hypothesis**: a hypothesis is an object, a property or an instance.
  Hypotheses are not bundled into structures (`…Data`, `…Hypotheses`); a structure is for an
  object with a name in the literature, has an example in `FourierMukaiExamples`, and no field
  that could be proved.
- **API.**  A definition comes with its characterizing lemmas (`@[simps]` or by hand) in its own
  file; other files use them, not its body (no `unfold`, `delta`, `show` or `rfl` on the body).
  Boilerplate repeated across proofs means a missing lemma or simp attribute: add it (for a simp
  lemma, in the simp-normal form the goal actually reaches) rather than repeat it.
- Arguments left of the colon when the proof would introduce them; binder types explicit; return
  types given.  No conjunctions as hypotheses, rarely disjunctions; `≠` in hypotheses, `<` in
  conclusions; Mathlib's normal forms.
- `def` by default; `abbrev` only when unfolding is intended, saying why in its docstring;
  `irreducible_def` only with a documented profiling need.  Avoid `nonrec` and numeric
  projections except on `Prod`, `And`, `Iff`, `Sigma`.
- Attributes where Mathlib puts them: `@[simp]`, `@[ext]`, `@[simps]`, `@[reassoc]`,
  `@[to_additive]`, `@[to_dual]`.
- **Instances.**  An instance passed with `@` means the typeclass design is wrong.  Composed or
  eta-expanded functions are bad keys; an instance needed in one or two places is better a plain
  argument.  Instances and structure values use `where`; named instances are `instFoo…`; every
  field of a structure or class has a docstring.
- **Linter findings** are fixed at the declaration or interface: no `nolint docBlame`, and an
  `unusedArguments` finding is fixed at the section variables or typeclass scope, not by
  rewriting the proof.

## Files and Documentation

Mathlib's style guide (<https://mathlib.org/contribute/style.html>) and documentation
requirements (<https://mathlib.org/contribute/doc.html>) apply where this file is silent.

- **Header**, exactly (the year the file is created), then imports, alphabetical and minimal:

  ```lean
  /-
  Copyright (c) 2026 Pat Lank. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Pat Lank
  -/
  ```

- **Module system.**  The library moves to it in one mechanical pass over all files; until then
  no file starts with `module`.
- **Module docstring** after the imports: a title, a summary, then those of `## Main
  definitions`, `## Main results`, `## Notation`, `## Implementation notes`, `## References`,
  `## Tags` that apply, in that order.
- **File names** are `UpperCamelCase` and name the subject, never a number, section, paper or task
  (`Preprints/<KEY>.lean` excepted).  One subject per file, split before 1 500 lines (the
  challenge files of `Preprints/` excepted: one per source and tier).  A new
  module goes into its root import file with a `#print axioms` line in the audit file; headline
  results are pinned in the statement checks.
- **Proof layout.**  `:= by` ends the statement line; statement continuations indented 4, proofs
  2; one tactic per line except short sequences of one idea; focusing dots; no blank lines inside
  a declaration; at most about 30 lines, split at natural intermediate statements; `fun x ↦`,
  `<|`; `calc` relations aligned.
- **Docstrings** on every definition, structure, class, named instance and main theorem, as
  mathematics for a reader: what it states or constructs, not how the proof goes.  Self-contained,
  opening with a summary, no history or boasting.  Code in backticks, mathematics in `$…$`.
- **References**: `[Key]` registered in `sources.toml`, cited precisely ("[GL26, Lemma 2.21]").
  A proof resting on an AxiomMath theorem names it and its Stacks tag in the docstring.

## Sources and Tags

- Sources are registered in `sources.toml`.  Only the orchestrator writes in `manuscripts/`,
  with a version the maintainer supplies.
- A citation of a preprint that is in `manuscripts/` is read in `manuscripts/<KEY>/main.tex`,
  never in its arXiv posting.
- Every result of a source is tagged on its declaration: `@[paper GL26 "lem:left_adjoint"]`,
  optionally with a part or variant; by number for a source without TeX labels
  (`@[paper ST01 "2.10"]`); Stacks results carry `@[stacks XXXX]`.
- Exactly one declaration per tag (and part) is the source's result, in the file of its subject.
  Its docstring begins with number and label (`**Lemma 7.4** (`lem:morph_adj`)`), quotes the
  printed statement in a paragraph `Source statement: …`, and says how the two relate when they
  differ.  Results are cited by number **and** label.
- `scripts/source_table.py` reads the numbered results of a TeX file and compares two versions;
  `scripts/tags.py` checks the tags against them.

## Architecture

The repository root is the Lake package; AxiomMath/Stacks (<https://github.com/AxiomMath/Stacks>,
Apache-2.0) is `StacksProject/`, a path dependency merged from `upstream`.  Nothing but Mathlib is
fetched.  `FORMALIZATION.md` maps the subject folders to the preprints.

```
FourierMukai/            the library, one folder per subject; ForMathlib/ and ForStacks/ hold
                         general results at Mathlib's and AxiomMath's paths
FourierMukai.lean        root of the modules on Mathlib alone (the default target)
FourierMukaiSpaces.lean  root of the modules on AxiomMath's algebraic spaces
FourierMukaiFull.lean    root of the whole library
Preprints/               the numbered results of each preprint, stated for the comparator
FourierMukaiExamples/    examples and non-vacuity instances; no library module imports it
FourierMukaiTest/        pins, axiom audits, tests, the comparator's solutions
comparator/              the comparator's configurations
StacksProject/           AxiomMath/Stacks, with the corrections of hard rule 8
manuscripts/  results/  scripts/  ci/  artifacts/  coordination/  sources.toml
```

- **Tiers.**  Each module is imported by the root of the lowest tier it fits: Mathlib alone; the
  AxiomMath modules of `scripts/axiommath/spaces-imports.txt`; the rest of AxiomMath.
- **Statements for the comparator.**  Each subject has a `Defs.lean` with the definitions the
  preprints' statements use.  A `Defs.lean` may import other modules of the library, and a definition
  there that a statement reaches counts as well: a change to any of them is a change to the trusted base.
  `Preprints/<KEY>.lean` (and `Spaces/`, `Full/` for the higher tiers) states each numbered result
  with `sorry`, importing only Mathlib, AxiomMath and `Defs.lean` files; Lake's comparator checks
  that the library proves each with the three standard axioms (`results/VERIFICATION.md`).  A
  result is stated in one tier; one not stated yet is a line of `Preprints/<KEY>.todo` with its
  reason (`scripts/check_preprints.py --help`).
- **The trusted base**, the definitions on which the meaning of the statements rests, is read
  against the mathematics (`results/STACKS_POLICY.md`, "Review").

## Verification Before Anything Is Called Proved

1. the module compiles at the repository root, exit 0;
2. no `error` in the output, and no new finding of the checks;
3. no `sorryAx`; axioms within `propext`, `Classical.choice`, `Quot.sound` (flatten wrapped
   `depends on axioms` lines first);
4. the proof is read, and the statement is read against the manuscript (hard rule 3);
5. **non-vacuity**: every hypothesis-carrying notion is shown satisfiable (an instance, or the
   zero object where meaningful).  Compactness is `FourierMukai.WeakApproximability.IsCompactAb`;
6. the whole library builds;
7. the statement checks pass.

Report the outcome of each step; say which were skipped.

## Checks

New and changed code adds no finding; findings in older code are in baselines that only shrink.
The orchestrator alone adds one kind of line: the module-system import warning of a new file,
which the module-system pass removes.  When every baseline is empty, every library builds with
`warningAsError = true`.  The checks run locally and in CI (`ci/ci.yml`, in the public repository) with the same commands;
`/mathlib-review` reviews a change against this file, and the `improve` skill golfs proofs
(its `check_patterns.py` flags `push_neg`, `:= by exact`, consecutive `rw`, … by hand).

| Check | Command | Covers | Baseline |
|---|---|---|---|
| Build and gates | `lake build`, `scripts/check_gates.py --log <log>` | errors and warnings (Mathlib's syntax linters); headers, module docstrings, root imports and layers; transition switches, `maxHeartbeats`, file length | `scripts/gates-baseline.txt` |
| Declaration linters | `scripts/lint_tiers.sh`; `lake exe runLinter` in CI | `docBlame`, `unusedArguments`, `simpNF`, …: `lint_tiers.sh` on all three tiers, `runLinter` on the first tier only (`runLinter FourierMukaiFull` checks nothing) | `scripts/nolints.json` |
| Text linters | `scripts/lint_style.sh` | the Unicode allow-list, …, in the three tiers, `FourierMukaiTest/`, `FourierMukaiExamples/` and `Preprints/` | `scripts/nolints-style.txt` |
| End-to-end | `scripts/verify_all.sh --ci` | the above; axiom audits; no forbidden keyword; pins; tags against the TeX; the comparator; the statement vocabulary of `Preprints/`; the self-tests of the rename and source scripts | — |
| Tests | `lake test` | `FourierMukaiTest` | — |

## Git and the Swarm

- **Repositories.**  Work happens in the private working repository, which holds the history and
  `coordination/`.  The public `lankp/Formalization-Project` receives verified states of `main`
  without `coordination/`, published by the orchestrator; nothing else is pushed there, and no
  work is based on it.  `coordination/WORKERS.md` says what is never published.
- **Branches.**  Work reaches `main` through a pull request on whose head
  `scripts/verify_all.sh --ci` passes, run by a session other than its author's; only the
  orchestrator merges, after the seven steps on the merged tree.  CI runs on each published
  state in the public repository.  Workers use the slots
  `worker/1` … `worker/16` and touch only the files their brief names.  A further branch exists
  only while it is necessary and is deleted when its reason ends.
- **Lean, Mathlib and AxiomMath move together**: `lean-toolchain` and the Mathlib revision equal
  `StacksProject/`'s, and change only when the orchestrator merges `upstream`.
- **Usage.**  The maintainer sets how many sessions work at once.  A free container always gets
  work: while a task is open, no session and no container stands idle.

## Reporting & Documentation

- **Reports**, to the maintainer and to the orchestrator, are short, plain and exact, written for
  a mathematician who has not followed the sessions:
  1. the result first, in one sentence; then only what the reader needs to judge it or act on it;
  2. one item, one statement: what is true now, in a full sentence, and whether anything is
     asked of the reader; an item with nothing new is left out;
  3. mathematics in mathematical words: a result is named by source, number and what it says,
     not by a Lean name, file, branch or commit, which are given only when the reader must find
     or use them;
  4. no working vocabulary: "the Lean statement assumes Lemma 4.6", not "the tagged twin
     carries a premise";
  5. exact claims: "proved", "built" and "checked" say what was run and on which state, and what
     was not checked; a number has its unit and what it counts; a difference between the Lean
     statement and the printed one is given as the two statements side by side;
  6. a question is the last paragraph, names each choice and gives a recommendation with its
     reason in one sentence;
  7. nothing an earlier report said is repeated unless it changed.
- Audits give the actual declarations and proposed text, and quote sources rather than
  paraphrase them.  Audit notes go to `artifacts/`.
- **Documentation describes the current state**, in the present tense: no history or dates (git
  keeps them).  Each fact is written once; every Markdown file is brought up to date after each
  finished task, and what is outdated or repeated is removed.  `python3 scripts/check_docs.py`
  reports no problem.
