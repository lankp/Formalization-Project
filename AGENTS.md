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
- **The proofs are the manuscripts' proofs**, for every single step: the same steps, in the same order, through
  the same intermediate statements; where the print cites a source for an argument, by the proof of that source.
  Where a step is missing or cannot stand, supply what is missing, keep every other step, and report it
  (principle 3).  Another proof than the printed one needs the maintainer's yes first.
- **What the libraries have is not proved again**: use the theorem of Mathlib or AxiomMath by its name,
  and name it in the docstring.  In a printed proof it stands for a step only where the print cites the fact or
  gives no argument.

1. **Direct tasks.**  A task names its results, its files, its exact target statements and what counts
   as done.  A blocked task reports the obstacle at once and takes the next item.
2. **Nothing is assumed.**  What a proof needs beyond Mathlib is proved in this repository, with its
   source, and listed in `results/LITERATURE.md` when it comes from the literature.
3. **Fill and record.**  An unclear step is worked out, not replaced.  What goes beyond the print is
   reported to the orchestrator, who records it for the maintainer; the work does not wait.
4. **Be direct.**  Formalize the printed proof in the most direct way; report a dead end quickly.
5. **Clean code.**  Small modules, no dead code, no scratch files.
6. **Write for a reader.**  Results keep their tags, docstrings read as mathematics, and
   `results/COVERAGE.md` maps results to declarations exactly.
7. **Generality.**  As general as the papers need, or as comes for free.  The tagged declaration implies
   the printed result; a further generalization is a row of `results/TODO.md`.

## Hard Rules

1. **No `sorry`, `admit`, `axiom`, `native_decide` or `unsafe`.**  Unfinished proofs are not committed.
   (`preprints/` holds statements with `sorry` by design; no library imports it.)
2. **No theorem is a hypothesis**: no `…Input` or `…Statement` premise, no result of a paper as a
   premise.  A result is used by its name.
3. **Every numbered result of a formalized manuscript is proved** by a tagged declaration whose
   statement implies the printed one; the docstring says how the two relate when they differ.
   Meanwhile it is a row of `results/TODO.md`.
4. **Pinned statements change only with the orchestrator**, who alone re-records
   `results/statement-baseline*.txt` (after `scripts/check_renames.py` for a renaming); the verifier may
   record additions.  The baselines of the checks likewise, and they only shrink.
5. **One notion, one definition**: Mathlib's if it has one, then that of a file taken from AxiomMath, else one here.
6. **New and changed code meets these rules before it is merged**: the checks have no new finding, and a
   session other than the author's has read the whole difference.
7. **Never write under `.github/workflows/`**: change `ci/ci.yml` and say so in the commit; the
   maintainer installs it.
8. **The files taken from AxiomMath are revised to these rules like all others.**  Each keeps its notices, its
   origin and the note that it was changed; the checks know it by them.  What the checks still
   find in them is in `scripts/taken-baseline.tsv` and `scripts/nolints.json`, which only shrink.
   The credit to AxiomMath in `README.md`, its licence and its notices are never removed; no other file
   compares the library with AxiomMath.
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

Lean and Mathlib `v4.35.0`.  Every command runs at the repository root.

```bash
scripts/setup.sh                        # toolchain, swap, vm.max_map_count, Mathlib's cache
lake build                              # the modules on Mathlib alone
lake build DerivedCategoriesAndAlgebraicGeometrySpaces
                                        # the modules on algebraic spaces, 2 to 3 h the first time
lake build DerivedCategoriesAndAlgebraicGeometryFull
                                        # the whole library, 6 to 8 h the first time, 16 GB + 16 GB swap
```

- "Checks", below, lists the checks.
- Mathlib comes from the cache, never from source.  Read the warnings, not just the exit code.
- One heavy build at a time per container.  A build of more than a few minutes runs detached:
  `scripts/axiommath/resume_build.sh start <Target>…`, then `… wait` once per turn until it ends.
- `scripts/setup.sh status` reports toolchain, memory, disk and the recorded build.
- Requirements name their git URL, and manifests are edited by hand: Lake's Reservoir lookup is refused
  by the session proxy.

## Tactic Selection

- `lia` for linear arithmetic over `ℕ`, `ℤ`, `Fin`, not `omega`; `linarith` over ordered fields.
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

**Namespaces.**  A general declaration, which uses none of the library's notions, lives in the namespace
of the Mathlib or AxiomMath type of its first explicit argument.  The rest is in `DCAG.<Subject>`.  A namespace
does not name the folder.  No name may exist in Mathlib or AxiomMath
already.  No namespace is named after a source, except in `preprints/` and the comparator's solutions.

**Statements and definitions.**

- **Hypotheses** are objects, properties or instances (hard rule 2).  They are not
  bundled into structures (`…Data`, `…Hypotheses`); a structure is an object with a name in the
  literature, with an example in `FourierMukaiTheory/Examples/` and no field that could be proved.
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

  A file taken from AxiomMath keeps its own notices, names its origin and says that it was changed.
- **Module system.**  Every file of `library/` starts with `module` and imports with `public import` unless
  only its proofs need the import.
- **Module docstring** after the imports: a title, a summary, then those of `## Main definitions`,
  `## Main results`, `## Notation`, `## Implementation notes`, `## References`, `## Tags` that apply.
- **One subject per file**, under 1 500 lines (the statement files of `preprints/` excepted), with an
  `UpperCamelCase` name for the subject, never a number or paper.  A new module goes into its root import
  file, with a `#print axioms` line in the audit file.
- **Proofs** are short and robust: about 30 lines at most, split at natural intermediate statements; one
  tactic per line except short sequences of one idea; focusing dots; `fun x ↦`, `<|`; statement
  continuations indented 4, proofs 2; no blank lines inside a declaration.
- **Docstrings** on every definition, structure, class, named instance and main theorem say in words what
  it states or constructs, not how the proof goes, with its source.  Code in backticks, mathematics in
  `$…$`.
- **The library reads without another source.**  A text says in its own words what is defined or stated; the
  source stands beside it as origin.  It explains a notion or notation of a source or names the declaration that
  defines it, speaks only of what its file has or names the declaration elsewhere, and calls no result an
  assumption that the library proves.  Every name, file and module that a text names exists.
- **References**: `[Key]` registered in `sources.toml`, cited precisely ("[GL26, Lemma 2.21]").  A proof
  resting on an AxiomMath theorem names it and its Stacks tag.

## Sources and Tags

- Sources are registered in `sources.toml`.  Only the orchestrator writes in `manuscripts/`, with a version
  the maintainer supplies.  A preprint that is there is read there, never in its arXiv posting.
- Every result of a source is tagged on its declaration: `@[paper GL26 "lem:left_adjoint"]`, by number for
  a source without TeX labels (`@[paper ST01 "2.10"]`), and `@[stacks XXXX]` for the Stacks Project.
- A Stacks tag in a text is carried by a declaration of the library or of Mathlib, or stands as origin: in parentheses
  in the docstring, or under "References".
- Exactly one declaration for each tag (and part) is the source's result.  Its docstring begins with number
  and label (`**Lemma 7.4** (`lem:morph_adj`)`), quotes the printed statement in a paragraph
  `Source statement: …`, and says how the two relate when they differ.
- `scripts/source_table.py` reads the numbered results of a TeX file and compares two versions;
  `scripts/tags.py` checks the tags against them.

## Architecture

The repository root is the Lake package; its only requirement is Mathlib.  What the library needs of AxiomMath/Stacks
(<https://github.com/AxiomMath/Stacks>, commit `f56a316`, Apache-2.0) stands in `library/`, each file in the chapter of its
subject.

```
library/                 the library: six folders, its parts; `FORMALIZATION.md` lists their chapters
library/lean/            the root files, which import the modules of each tier
  DerivedCategoriesAndAlgebraicGeometry.lean        the modules on Mathlib alone (the default target)
  DerivedCategoriesAndAlgebraicGeometrySpaces.lean  the modules on AxiomMath's algebraic spaces
  DerivedCategoriesAndAlgebraicGeometryFull.lean    the whole library, divided into the files of `DerivedCategoriesAndAlgebraicGeometryFull/`
preprints/               the numbered results of each preprint, stated for the comparator
test/                    pins, axiom audits, tests, the comparator's solutions
comparator/              the comparator's configurations
manuscripts/  results/  scripts/  ci/  artifacts/  coordination/  sources.toml
```

- **Layout.**  The parts, in their order: `Preliminaries`, `SchemeTheory`, `AlgebraicSpaceTheory`, `TriangulatedCategories`,
  `DerivedCategoriesInGeometry`, `TopicsForDerivedCategoriesInGeometry`.  The chapters are named as in the Stacks
  Project, except for the subjects of the manuscripts.  Of AxiomMath only what is needed is taken in.
  1. A file's place is given by the Stacks tag of what it states, else by its subject.
  2. It imports only from its own or an earlier part, and a general lemma stands in the part of its content.
  3. `library/`, `library/lean/` and `test/` are source folders (`srcDir`): `library/TriangulatedCategories/Defs.lean`
     is the module `TriangulatedCategories.Defs`.
  4. `FourierMukaiTheory/Examples.lean` lists the examples and non-vacuity instances that no other module imports.
- **Tiers.**  Each module is imported by the root of the lowest tier it fits: Mathlib alone; the modules
  of `scripts/axiommath/spaces-imports.txt`, taken from AxiomMath; the whole library.  A file taken from AxiomMath is in no
  root file; it is there because one of ours needs it.  It may import modules of ours, but no root file.
- **Statements for the comparator.**  Each subject has a `Defs.lean` with the definitions the preprints'
  statements use.  `preprints/<KEY>.lean` (and `Spaces/`, `Full/` for the higher tiers) states each numbered
  result with `sorry`, importing only Mathlib, AxiomMath and `Defs.lean` files; Lake's comparator checks that
  the library proves each with the three standard axioms (`results/VERIFICATION.md`).  A result is stated in
  one tier; one not stated is a line of `preprints/<KEY>.todo` with its reason.  A solution file imports first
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
   where meaningful).  Compactness is `DCAG.WeakApproximability.IsCompactAb`;
6. the whole library builds;
7. the statement checks pass.

Report the outcome of each step; say which were skipped.

## Checks

Our code has no finding: its baselines are empty and stay so.  The checks run locally and in CI with the same
commands.  `/mathlib-review` reviews a change against this file; the `improve` skill shortens proofs.

| Check | Command | Covers | Baseline |
|---|---|---|---|
| Build and gates | `lake build`, `scripts/check_gates.py --log <log>` | errors and warnings; headers, module docstrings, root imports and layers; `maxHeartbeats` and transition switches; file length | `scripts/gates-baseline.txt` |
| Declaration linters | `scripts/lint_tiers.sh` | `docBlame`, `unusedArguments`, `simpNF`, … on all three tiers; with `--first`, as in CI, on the first; with `--spaces` on two | `scripts/nolints.json`, for AxiomMath's files |
| Findings by file | `scripts/check_taken.py` | AxiomMath's files and ours, by kind; `--table` counts AxiomMath's by part | `scripts/taken-baseline.tsv`, `scripts/own-baseline.tsv` |
| Growth | `scripts/check_growth.py` | per Lean file: `change`, `show … from rfl`, local instances, `letI` in statements (printed only), applied `@f`, `rfl` after `simp` or `rw` | `origin/main`, or the commit `--base` |
| Pinned statements | `scripts/check_statements.sh` | the first tier; the others with `--spaces`, `--full` | `results/statement-baseline*.txt` |
| Texts | `scripts/check_texts.py` | names, files and tags in docstrings and comments exist; no text, heading or line of a list is only a number | `scripts/texts-baseline.tsv` |
| Text linters | `scripts/lint_style.sh` | the Unicode allow-list, …; needs no build | `scripts/nolints-style.txt` |
| End-to-end | `scripts/verify_all.sh` (`--ci`, `--full`) | the above; axiom audits; forbidden keywords; pins; tags against the TeX; the comparator; `preprints/`; self-tests of the scripts | — |
| Tests | `lake test` | `test/` | — |

## Git and the Swarm

- **Repositories.**  Work happens in the private working repository.  The public
  `lankp/Formalization-Project` receives verified states of `main` without `coordination/`, published by the
  orchestrator; nothing else is pushed there, and no work is based on it.
- **Branches.**  Work reaches `main` through a pull request on whose head `scripts/verify_all.sh --ci` passes,
  run by a session other than its author's.  Only the orchestrator merges, after the seven steps on the merged
  tree.  Workers use the slots `worker/<n>` and touch only the files their brief names.  A further branch is
  deleted when its reason ends.
- **Lean and Mathlib move together**: `lean-toolchain` and the Mathlib revision change only with the orchestrator.
- **Usage.**  The maintainer sets how many sessions work at once.  While a task is open, no container stands
  idle.

## Orchestrators

`coordination/ORCHESTRATOR.md` has the procedures, `coordination/STATE.md` the present state, and
`coordination/TWO-ORCHESTRATORS.md` the division between two.  Each of them keeps to this order, for every result:

| Step | Who | What |
|---|---|---|
| 1. Step table | author | the printed steps, quoted, each with the lemma that gives it, or "gap, filled by …" |
| 2. Before the proof | orchestrator | the table is read against the print; no proof begins before |
| 3. Proof | author | as printed; gaps are filled and recorded |
| 4. Reading against the print | another session | lists the printed steps from the manuscript alone, then finds each in Lean |
| 5. Reading for quality | another session | the whole difference, with `/mathlib-review` |
| 6. Checks | another session | `scripts/verify_all.sh --ci` on the exact head; for the third tier the full build, pins, linters, comparator and kernel |
| 7. Merge | orchestrator | only if `coordination/scripts/check_steps.py` and `check_quality.py` block nothing |
| 8. Publication | orchestrator | the public run is read, and a red one is repaired at once |

- **No exception** to the print is allowed by an orchestrator or a worker.  A printed step that is wrong goes to the
  maintainer: its words, the reason, a proposal.  The step waits.
- **Nothing is merged with a promise to repair it later.**  A finding goes back to the author first.
- **The maintainer decides** on the print, on statements, on what is released and on the number of sessions.  A
  manuscript that is not released appears in nothing public.
- **The maintainer's chat** gets decisions and finished manuscripts; all else stands in `coordination/STATE.md`.
- **Sessions work in few, large commands with short output**, since each command reads the whole conversation again.  A
  session at rest is woken only for work, and a new task goes to a session with a short conversation.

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
