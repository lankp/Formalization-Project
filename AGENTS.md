# Agent Guidelines

The rules for every session and contributor (`CLAUDE.md` points here).  In the private working
repository, `coordination/` organizes the work, and a worker also follows
`coordination/WORKERS.md` and its brief.  If two documents disagree, fix the outdated one and say so
in the commit message.  Code comments that cite "`CLAUDE.md`" with a number mean the lists below.

**Purpose.**  A Lean formalization of topics in commutative algebra, algebraic geometry, singularity
theory and derived categories, free for others to use.  Contributing it to Mathlib is not planned.

## Mathematical Fidelity

- **The preprints are the source of truth**: the current versions in `manuscripts/<KEY>/main.tex`,
  registered in `sources.toml`.  A Lean rendering that turns out false or vacuous is wrong, not the
  manuscript.  No definition or statement is weakened to ease a proof.
- **The proofs are the manuscripts' proofs**: the same steps, in the same order, through the same
  intermediate statements.  Where a step is missing or cannot stand, supply what is missing, keep every
  other step, and report it (principle 3).
- **What the libraries have is not proved again**: use the theorem of Mathlib or AxiomMath by its name,
  and name it in the docstring.

1. **Direct tasks.**  A task names its results, its files, its exact target statements and what counts
   as done.  A blocked task reports the obstacle at once and takes the next item.
2. **Nothing is assumed.**  What a proof needs beyond Mathlib is proved in this repository, with its
   source, and listed in `results/LITERATURE.md` when it comes from the literature.
3. **Fill and record.**  An unclear step is worked out, not replaced.  What goes beyond the print is
   reported to the orchestrator, who records it for the maintainer; the work does not wait.
4. **Be direct.**  Formalize the printed proof in the most direct way; report a dead end quickly.
5. **Clean code.**  Small modules, one definition for each notion, no dead code, no scratch files.
6. **Write for a reader.**  Results keep their tags, docstrings read as mathematics, and
   `results/COVERAGE.md` maps results to declarations exactly.
7. **Generality.**  As general as the papers need, or as comes for free.  The tagged declaration implies
   the printed result; a further generalization is a row of `results/TODO.md`.

## Hard Rules

1. **No `sorry`, no `axiom`.**  Unfinished proofs are not committed.  (`Preprints/` holds statements
   with `sorry` by design; no library imports it.)
2. **No theorem is a hypothesis**: no `…Input` or `…Statement` premise, no result of a paper as a
   premise.  A result is used by its name.
3. **Every numbered result of a formalized manuscript is proved** by a tagged declaration whose
   statement implies the printed one; the docstring says how the two relate when they differ.
   Meanwhile it is a row of `results/TODO.md`.
4. **Pinned statements change only with the orchestrator**, who alone re-records
   `results/statement-baseline*.txt` (after `scripts/check_renames.py` for a renaming); the verifier may
   record additions.  The baselines of the checks likewise, and they only shrink.
5. **One notion, one definition**: Mathlib's if it has one, then AxiomMath's (`StacksCore` before
   `StacksFrontier`), else one here.
6. **New and changed code follows these rules**; the checks block a merge on any new finding.
7. **Never write under `.github/workflows/`**: change `ci/ci.yml` and say so in the commit; the
   maintainer installs it.
8. **AxiomMath's files are edited only to correct them**, in a task whose brief names the file, with the
   repairs its dependents need.  Each change is a row of `results/AXIOMMATH_EDITS.md`.  Two other
   changes need the maintainer's agreement to that very change: a definition rewritten to a value equal by
   `rfl`, and a proof replaced by one the kernel checks faster, the statement unchanged.
   The credit to AxiomMath in `README.md`, its licence and its notices are never removed.
9. **No secrets**: no token, key or password, and nothing about the maintainer's accounts.
10. **One tone, one style.**  Every file is minimal and crisp and reads like `README.md`: short sentences, a table
    where it is shorter than text, no commentary, no fact twice.  This holds for Markdown files, docstrings,
    comments and script heads.

## Commit Provenance

- Commit messages say what happened and why.
- An AI-assisted commit has a `Co-Authored-By:` trailer for each AI system, as the session's
  instructions give it, and the session link where there is one.
- `main` only moves forward: no force-push, no rewriting of pushed history.

## Build & Lint Workflow

Lean and Mathlib `v4.35.0`, as in `StacksProject/`.  Every command runs at the repository root.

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
  `scripts/axiommath/resume_build.sh start <Target>…`, then `… wait` once per turn until it ends.
- `scripts/setup.sh status` reports toolchain, memory, disk and the recorded build;
  `python3 -I scripts/axiommath/built.py StacksProject <Module>` lists what a target still needs.
- Requirements name their git URL, and manifests are edited by hand: Lake's Reservoir lookup is refused
  by the session proxy.

## Tactic Selection

- `lia` for linear arithmetic over `ℕ`, `ℤ`, `Fin`, not `omega`, except where it searches through hypotheses on
  derived categories: `linarith` there; `linarith` over ordered fields.
- `grind` not in category-theoretic contexts, where it is expensive, nor for arithmetic.
- `push Not`, not `push_neg` (deprecated) or `by_contra!`, which calls it.
- A terminal `simp` is not squeezed; a non-terminal one is `simp only [...]`.
- No `erw`, and no `rfl` after `simp` or `rw` to force unfolding: add the missing lemma.

## No Elaboration Hacks

- Find why a proof is slow with the profiler (`set_option trace.profiler true in`, with
  `trace.profiler.useHeartbeats true`; `set_option diagnostics true in` for unfolding and instances);
  remove the options before the commit.
- No new `set_option maxHeartbeats`, `set_option backward.…` or `allowUnsafeReducibility`; an existing
  one keeps the comment saying why, and their number only falls.
- No override of `autoImplicit`, `relaxedAutoImplicit` or `maxSynthPendingDepth`.
- No local instance or priority as a workaround for a missing lemma or a wrong class design.
- No `field := ?_` splits to force elaboration, no blind tactic substitutions.
- No `sorry`, `axiom`, `admit`, `native_decide` or `unsafe`.

## Naming & API Design

Names describe the mathematics, not where it comes from: `isOpen_fmLocus`, not `theorem_1_2`.
Mathlib's naming conventions apply (<https://mathlib.org/contribute/naming.html>):

- theorems `snake_case`; `Prop`s and `Type`s `UpperCamelCase`; other terms `lowerCamelCase`;
- a function is named after its value; a theorem after its statement, conclusion first, hypotheses
  after `_of_`, with Mathlib's abbreviations;
- predicates are prefixes, except Mathlib's suffix predicates (`_injective`, `_mono`, …); `Prop`-valued
  assumptions are classes or definitions named `IsFoo`;
- no result number, paper, tag, task or status in a name (`lemma_9_1`, `…Statement`, `…Input`,
  `…_holds`, `…Paper`); a tag is an attribute.

A renamed declaration keeps no deprecated alias; renames go through a table and
`scripts/apply_renames.py`.

**Namespaces.**  A declaration of `FourierMukai/ForMathlib/` uses none of the library's notions and lives
in the namespace of its first explicit argument's Mathlib type; `FourierMukai/ForStacks/` likewise for
AxiomMath's types.  The rest is in `FourierMukai.<Subject>`.  No name may exist in Mathlib or AxiomMath
already.  No namespace is named after a source, except in `Preprints/` and the comparator's solutions.

**Statements and definitions.**

- **No theorem as a hypothesis**: a hypothesis is an object, a property or an instance.  Hypotheses are not
  bundled into structures (`…Data`, `…Hypotheses`); a structure is an object with a name in the
  literature, with an example in `FourierMukaiExamples` and no field that could be proved.
- **API.**  A definition comes with its characterizing lemmas in its own file or, for a definition in a
  `Defs.lean`, in the module beside it; other files use them, not its body (no `unfold`, `delta`, `show` or
  `rfl` on it).  Repeated boilerplate means a missing lemma.
- Arguments stand left of the colon when the proof would introduce them; binder and return types are
  given.  No conjunctions as hypotheses; `≠` in hypotheses, `<` in conclusions; Mathlib's normal forms.
- `def` by default; `abbrev` only when unfolding is intended, saying why; `irreducible_def` only with a
  documented need.  No numeric projections except on `Prod`, `And`, `Iff`, `Sigma`.
- Attributes where Mathlib puts them: `@[simp]`, `@[ext]`, `@[simps]`, `@[reassoc]`, `@[to_additive]`,
  `@[to_dual]`.
- **Instances.**  Passing an instance with `@` means that the class design is wrong.  Instances and structure
  values use `where`; named instances are `instFoo…`; every field has a docstring.
- **Linter findings** are fixed at the declaration or its variables, not silenced.

## Files and Documentation

Mathlib's style guide (<https://mathlib.org/contribute/style.html>) and documentation requirements
(<https://mathlib.org/contribute/doc.html>) apply where this file is silent.

- **Header**, exactly (the year the file is created), then imports, alphabetical and minimal:

  ```lean
  /-
  Copyright (c) 2026 Pat Lank. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Pat Lank
  -/
  ```

  A file taken from AxiomMath keeps its own notices, names its origin and says when it was changed.
- **Module system.**  Every file of `FourierMukai/` starts with `module` and imports with `public import` unless
  only its proofs need the import.
- **Module docstring** after the imports: a title, a summary, then those of `## Main definitions`,
  `## Main results`, `## Notation`, `## Implementation notes`, `## References`, `## Tags` that apply.
- **One subject per file**, under 1 500 lines (the statement files of `Preprints/` excepted), with an
  `UpperCamelCase` name for the subject, never a number or paper.  A new module goes into its root import
  file, with a `#print axioms` line in the audit file.
- **Proofs** are short and robust: about 30 lines at most, split at natural intermediate statements; one
  tactic per line except short sequences of one idea; focusing dots; `fun x ↦`, `<|`; statement
  continuations indented 4, proofs 2; no blank lines inside a declaration.
- **Docstrings** on every definition, structure, class, named instance and main theorem say in words what
  it states or constructs, not how the proof goes, with its source.  Code in backticks, mathematics in
  `$…$`.
- **References**: `[Key]` registered in `sources.toml`, cited precisely ("[GL26, Lemma 2.21]").  A proof
  resting on an AxiomMath theorem names it and its Stacks tag.

## Sources and Tags

- Sources are registered in `sources.toml`.  Only the orchestrator writes in `manuscripts/`, with a version
  the maintainer supplies.  A preprint that is there is read there, never in its arXiv posting.
- Every result of a source is tagged on its declaration: `@[paper GL26 "lem:left_adjoint"]`, by number for
  a source without TeX labels (`@[paper ST01 "2.10"]`), and `@[stacks XXXX]` for the Stacks Project.
- Exactly one declaration for each tag (and part) is the source's result.  Its docstring begins with number
  and label (`**Lemma 7.4** (`lem:morph_adj`)`), quotes the printed statement in a paragraph
  `Source statement: …`, and says how the two relate when they differ.
- `scripts/source_table.py` reads the numbered results of a TeX file and compares two versions;
  `scripts/tags.py` checks the tags against them.

## Architecture

The repository root is the Lake package.  AxiomMath/Stacks (<https://github.com/AxiomMath/Stacks>,
Apache-2.0) is `StacksProject/`, a path dependency; nothing but Mathlib is fetched.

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

- **Planned layout.**  One independent library in `library/`, the package `DerivedCategoriesAndAlgebraicGeometry`, with
  only what is needed of AxiomMath taken in.  Its parts are those of `FORMALIZATION.md`, "Table of contents"; its
  chapters are named as in the Stacks Project, except for the subjects of the manuscripts.  Every new file fits it now:
  1. its place is named when it is written: by the Stacks tag of what it states, else by its subject;
  2. it imports only from its own or an earlier part, and a general lemma stands in the part of its content;
  3. it has one subject, so that it moves as a whole.
- **Tiers.**  Each module is imported by the root of the lowest tier it fits: Mathlib alone; the AxiomMath
  modules of `scripts/axiommath/spaces-imports.txt`; the rest of AxiomMath.
- **Statements for the comparator.**  Each subject has a `Defs.lean` with the definitions the preprints'
  statements use.  `Preprints/<KEY>.lean` (and `Spaces/`, `Full/` for the higher tiers) states each numbered
  result with `sorry`, importing only Mathlib, AxiomMath and `Defs.lean` files; Lake's comparator checks that
  the library proves each with the three standard axioms (`results/VERIFICATION.md`).  A result is stated in
  one tier; one not stated yet is a line of `Preprints/<KEY>.todo` with its reason.  A solution file imports first
  what its statement file imports, in that order, and so does each file of its folder: Lean keeps the last imported
  of two theorems with one name, and finds instances in the same way.
- **The trusted base** is every definition a statement reaches, in `Defs.lean` files or in modules these
  import.  It is read against the mathematics (`artifacts/trusted-base/README.md`), and so is every change
  to it.

## Verification Before Anything Is Called Proved

1. the module compiles at the repository root, exit 0;
2. no `error` in the output, and no new finding of the checks;
3. no `sorryAx`; axioms within `propext`, `Classical.choice`, `Quot.sound` (flatten wrapped
   `depends on axioms` lines first);
4. the proof is read, and the statement is read against the manuscript (hard rule 3);
5. **non-vacuity**: every hypothesis-carrying notion is shown satisfiable (an instance, or the zero object
   where meaningful).  Compactness is `FourierMukai.WeakApproximability.IsCompactAb`;
6. the whole library builds;
7. the statement checks pass.

Report the outcome of each step; say which were skipped.

## Checks

No code has a finding: the baselines are empty and stay so.  The checks run locally and in CI with the same
commands.  `/mathlib-review` reviews a change against this file; the `improve` skill shortens proofs.

| Check | Command | Covers | Baseline |
|---|---|---|---|
| Build and gates | `lake build`, `scripts/check_gates.py --log <log>` | errors and warnings; headers, module docstrings, root imports and layers; `maxHeartbeats` and transition switches; file length | `scripts/gates-baseline.txt` |
| Declaration linters | `scripts/lint_tiers.sh`; `lake exe runLinter` in CI | `docBlame`, `unusedArguments`, `simpNF`, …: `lint_tiers.sh` on all three tiers, `runLinter` on the first only | `scripts/nolints.json` |
| Text linters | `scripts/lint_style.sh` | the Unicode allow-list, … | `scripts/nolints-style.txt` |
| End-to-end | `scripts/verify_all.sh --ci` | the above; axiom audits; forbidden keywords; pins; tags against the TeX; the comparator; `Preprints/`; self-tests of the scripts | — |
| Tests | `lake test` | `FourierMukaiTest` | — |

## Git and the Swarm

- **Repositories.**  Work happens in the private working repository.  The public
  `lankp/Formalization-Project` receives verified states of `main` without `coordination/`, published by the
  orchestrator; nothing else is pushed there, and no work is based on it.
- **Branches.**  Work reaches `main` through a pull request on whose head `scripts/verify_all.sh --ci` passes,
  run by a session other than its author's.  Only the orchestrator merges, after the seven steps on the merged
  tree.  Workers use the slots `worker/<n>` and touch only the files their brief names.  A further branch is
  deleted when its reason ends.
- **Lean, Mathlib and AxiomMath move together**: `lean-toolchain` and the Mathlib revision equal
  `StacksProject/`'s and change only with the orchestrator.
- **Usage.**  The maintainer sets how many sessions work at once.  While a task is open, no container stands
  idle.

## Reporting & Documentation

- **Reports** are short, plain and exact, for a mathematician who has not followed the sessions:
  1. the result first, in one sentence; then only what the reader needs to judge it or act on it;
  2. one item, one statement; an item with nothing new is left out;
  3. mathematics in mathematical words: a result is named by source, number and what it says, not by a Lean
     name, file, branch or commit, unless the reader must find or use them;
  4. no working vocabulary: "the Lean statement assumes Lemma 4.6", not "the tagged twin carries a premise";
  5. exact claims: "proved", "built" and "checked" say what was run, on which state, and what was not checked;
     a number has its unit;
  6. a question is the last paragraph, names each choice and gives a recommendation with its reason;
  7. nothing is repeated unless it changed.
- Audits give the actual declarations and quote sources.  Audit notes go to `artifacts/`.
- **Documentation** follows hard rule 10 and describes the current state, in the present tense, without history or
  dates.  What is outdated or repeated is removed after each finished task.  `python3 scripts/check_docs.py`
  reports no problem.
