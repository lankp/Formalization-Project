# Agent Guidelines for FourierMukai

These are the rules every session working in this repository follows (`CLAUDE.md` points here).
`README.md` is the summary.  In the private working repository, `coordination/` holds how the work
is organized: the orchestrator's procedures, the state of the work, the workers' guide and the wave
briefs; a worker follows `coordination/WORKERS.md` and its brief.  If two documents disagree, fix
the one that is out of date and say so in the commit message.  Comments in the code that cite
"`CLAUDE.md`" with a rule, principle or verification step refer to the numbered lists below.

## Mathematical Fidelity

**The preprints are the source of truth.**  The project formalizes the maintainer's preprints
(registered in `sources.toml`), in the authors' current versions in `manuscripts/<KEY>/main.tex`,
with everything their proofs need.  A manuscript is correct as stated: a Lean rendering that
turns out false or vacuous is refuted in the tree, and does not show the manuscript wrong.  Never
weaken a definition or a statement to make a proof easier; if a proof needs a stronger
hypothesis than the manuscript, the proof strategy is wrong.

Working principles:

1. **Waves target direct tasks.**  Each task is a named list of results or directories with the
   files it may touch.  The brief fixes the exact target statements before the work starts, and
   says what counts as done.  No exploratory or open-ended tasks; a task that finds its target
   blocked reports the precise obstacle at once and takes the next item.
2. **Nothing is assumed except Mathlib and AxiomMath.**  Whatever a proof needs that they lack
   is formalized here, whatever its source (a step a manuscript leaves to the reader, a Stacks
   tag, a result of another paper), citing the source in the docstring.  Every item formalized
   from the literature is listed in `results/LITERATURE.md`.
3. **Ask.**  If a step of a manuscript is unclear or a statement looks wrong, send the precise
   question to the orchestrator, who asks the maintainer (the author).  Do not guess.
4. **Decide effectively and efficiently.**  Route work to the session that already has the right
   build; prefer the shortest correct route; report a dead end quickly instead of working around
   it.
5. **Clean code and architecture.**  One directory per subject, small modules, no duplicated
   definitions (reuse, do not redefine), no dead code, no scratch files.  Refactor duplication
   when found.  New and changed code passes every check below ("Checks"); the baselines of
   findings in older code only shrink.
6. **Write for a reader.**  Every result of a source keeps a stable identifier (its tag),
   docstrings read as mathematics for a human reader, names are descriptive, and
   `results/COVERAGE.md` stays an exact map from results to declarations.  The code is written
   so that it could be offered to Mathlib or AxiomMath as it stands.
7. **Generality.**  The library states each result in the generality that fits it (Mathlib's
   practice: the weakest natural hypotheses, the general setting, Mathlib's normal forms), not
   in a manuscript's wording.  The tagged declaration of a manuscript's result is that
   statement when it implies the printed one, or else a corollary next to it in the same file.
   A statement is not generalized beyond what the library uses or what comes for free; a
   generalization that does not come for free is a row of `results/TODO.md`.

## Hard Rules

1. **No `sorry`, no `axiom`.**  Unfinished proofs are not committed.  An open target is a row of
   `results/COVERAGE.md`.  (The statements of `Preprints/` are the comparator's input, with
   `sorry` by design; no library imports them.)
2. **Nothing is assumed** beyond Mathlib and AxiomMath.  No theorem is taken as a hypothesis:
   no `…Input` or `…Statement` premise, no result of a paper as a premise.  A result is used by
   its name.  (The existing premises, and the named hypotheses of the older layer listed in
   `results/OPEN_INPUTS.md`, are removed by wave A.)
3. **Every numbered result of a formalized manuscript is proved.**  It has a tagged declaration
   in the library, in the file of its subject, whose statement implies the printed one, in the
   form and generality that fit the library; its docstring says how it relates to the printed
   statement when they differ.  The proof need not follow the manuscript's route.  A rendering
   that is weaker than the printed statement, or false, is not accepted: the missing
   mathematics is formalized, or the precise point is put to the maintainer, and until then the
   result is an open item of `results/TODO.md`.
4. **Pinned statements change only with the orchestrator.**  The baselines in
   `results/statement-baseline*.txt` are re-recorded only by the orchestrator (after
   `scripts/check_renames.py` for a renaming task), or by the verifier for additions only.  The
   same holds for the baselines of the checks, which only shrink.
5. **Mathlib first, then AxiomMath.**  What Mathlib has is taken from Mathlib, and what
   AxiomMath has (`StacksCore`, then `StacksFrontier`) from AxiomMath; the docstring says so.
   Never redefine what either has, and never define the same notion twice here.
6. **These guidelines are followed** by all new and changed code; the checks block a merge on
   any new finding.
7. **Never write under `.github/workflows/`** (the connection lacks the permission): change
   `ci/ci.yml` and say so in the commit; the maintainer installs it.
8. **AxiomMath's files are edited only to correct them.**  `StacksProject/` is
   AxiomMath/Stacks, merged from `upstream`.  A file there changes only in a task whose brief
   names it, to correct a definition or a statement that does not say what the Stacks Project
   says, with the repairs its dependents then need.  Every such change is a row of
   `results/AXIOMMATH_EDITS.md` and is offered upstream; the merges of `upstream`, which only
   the orchestrator does, keep these changes until upstream has them.
9. **No secrets.**  No token, key or password, and nothing about the maintainer's accounts, is
   committed.

## Commit Provenance

- Commit messages describe what actually happened and why.
- Every AI-assisted commit discloses it: the session's model in a `Co-Authored-By:` trailer, as
  the session's instructions give it, and the session link where the session provides one.  If
  several AI systems contributed, each has its trailer; help limited to review or planning is
  still recorded truthfully in the body.
- `main` only moves forward: no force-push, no rewriting of pushed history.

## Build & Lint Workflow

Lean `v4.35.0` and Mathlib `v4.35.0`, AxiomMath's (`StacksProject/lean-toolchain` and
`StacksProject/lake-manifest.json`).  Every command runs at the repository root.

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get                      # Mathlib oleans (again when the manifest changes)
lake build                              # FourierMukai: the modules on Mathlib alone
lake build FourierMukaiSpaces           # ~6 700 AxiomMath modules, more than an hour the first time
lake build FourierMukaiFull             # the whole library, on the full AxiomMath build
lake exe runLinter                      # Mathlib's declaration linters (scripts/nolints.json)
lake exe lint-style FourierMukai FourierMukaiSpaces FourierMukaiFull   # Mathlib's text linters
python3 scripts/check_gates.py          # the other gates (scripts/gates-baseline.txt; --help)
lake test                               # FourierMukaiTest
scripts/check_statements.sh             # pinned statements (also --spaces, --full)
lake build Preprints FourierMukaiComparator   # the statements of the preprints, and their proofs
lake comparator --config comparator/LP26.json  # Lake's comparator, one preprint (needs bwrap)
lake build PreprintsSpaces FourierMukaiComparatorSpaces   # the second tier's, on FourierMukaiSpaces
lake comparator --config comparator/Spaces/LP26.json
python3 scripts/check_preprints.py      # the statement vocabulary (also --self-test)
scripts/verify_all.sh                   # the seven verification steps end to end (--help)
scripts/verify_all.sh --full            # also FourierMukaiFull: on the full build
```

- `lake build` builds only the default targets; Mathlib comes from the cache, never from
  source.  Read the warnings, not just the exit code.
- AxiomMath's modules build into `StacksProject/.lake/build`; Mathlib and its dependencies are
  in `.lake/packages`.  `python3 -I scripts/axiommath/built.py StacksProject <Module>` lists the
  AxiomMath modules of a target not yet built.
- `FourierMukaiFull` needs the full AxiomMath build (~19 000 modules, ~17 h, 16 GB + 16 GB
  swap).  One heavy build at a time per container.
- After a container restart (`uptime`) the build needs swap and `vm.max_map_count=262144`, else
  imports fail with "failed to read file ...olean".  The session-start hook in
  `.claude/settings.json` restores both; otherwise run `swapon /home/user/.swapfile; sysctl -w
  vm.max_map_count=262144`.
- A build of more than a few minutes runs detached and recorded, so that it survives the
  session's limits and is restarted after a container restart:
  `scripts/axiommath/resume_build.sh start <Target>...` starts it (log `.scratch/build.log`),
  `… status` reports it, and `scripts/axiommath/resume_build.sh` without arguments restarts a
  build that was cut off (the session-start hook calls it).  A command the session runs in the
  background is stopped after two hours.
- If `lean` is missing, install the toolchain as in `coordination/WORKERS.md`, "Set-up".
- Lake's Reservoir lookup is refused by the session proxy: requirements name their git URL, and
  `lake update` is replaced by editing the manifest (`coordination/ORCHESTRATOR.md`, item 13).

## Tactic Selection

- **`lia`** for linear arithmetic over `ℕ`, `ℤ` and `Fin` in new code, not `omega`.
- **`grind`** is powerful but expensive in category-theoretic contexts, where it explores
  irrelevant functor and subobject structure; do not use it for arithmetic goals.
- **`linarith`** for linear arithmetic over ordered fields.
- **`push Not`**, not `push_neg` (deprecated), and not `by_contra!`, which calls it.
- Terminal `simp` is not squeezed; a non-terminal `simp` is `simp only [...]` (the `flexible`
  linter).  No `erw`, and no `rfl` after `simp` or `rw` to force unfolding: add the missing API
  lemma instead.

## Diagnosing Heartbeat Issues

Use Lean's profiler; never guess:

```lean
set_option trace.profiler true in
set_option trace.profiler.useHeartbeats true in
set_option trace.profiler.threshold 5000 in
theorem my_slow_theorem ...
```

Read the output, find the expensive tactic, replace it with something targeted, and remove the
profiler options before committing.  `set_option diagnostics true in` shows unfolding counts and
instance resolution statistics.

## No Elaboration Hacks

- No new `set_option maxHeartbeats`: if you cannot remove a bump, you have not found the cause
  (profile first).  An existing override keeps the comment stating why until it goes.
- No `field := ?_` splits to force independent elaboration, no blind tactic substitutions.
- No `set_option` overriding `autoImplicit`, `relaxedAutoImplicit` or `maxSynthPendingDepth`.
- No new `set_option backward.…` or `allowUnsafeReducibility`: they are Lean's transition
  switches, which Lean removes after a transition.  Their number only falls.
- No `sorry`, `axiom`, `admit`, `native_decide` or `unsafe`.

## Lint Cleanup

Treat linter failures as problems of declarations and interfaces first.  No `nolint docBlame`,
and no proof rewrites just to satisfy `unusedArguments`: hidden unused arguments often come from
section variables or typeclass scope, so fix the boundary, not the proof.  Keep proof edits
trivial during cleanup.

## Naming & API Design

Names describe mathematical content, not bibliographic provenance: `isOpen_fmLocus`, not
`theorem_1_2`.  Mathlib's naming conventions apply
(<https://mathlib.org/contribute/naming.html>):

- theorems in `snake_case`; `Prop`s and `Type`s (structures, classes, inductives) in
  `UpperCamelCase`; other terms in `lowerCamelCase`; an `UpperCamelCase` name inside a
  `snake_case` one is written in `lowerCamelCase`; acronyms as a group (`LE`, `le`);
- a function is named like its value; a theorem after its statement, conclusion first,
  hypotheses after `_of_` (`isPerfect_of_isRelativelyPerfect`), with Mathlib's abbreviations;
- predicates are prefixes (`isCompact_iff…`), except Mathlib's suffix predicates (`_injective`,
  `_mono`, …); structural lemmas as in Mathlib (`ext`, `ext_iff`, `_inj`, `induction_on`);
  `Prop`-valued assumptions are classes or definitions named `IsFoo`;
- no name carries a result number, a paper, a tag, a task or a status: no `lemma_9_1`, `…M1`,
  `…Statement`, `…Input`, `…_holds`, `…_unconditional`, `…Paper`.  A tag is an attribute.

Before renaming public API, look at the nearest Mathlib precedents.  A renamed or moved
declaration keeps no deprecated alias; renames go through a table and `scripts/apply_renames.py`.

**Namespaces.**  A declaration in `FourierMukai/ForMathlib/` lives in Mathlib's namespaces: one
about a Mathlib type `T` (the type of its first explicit argument) in `T`'s namespace, so that
dot notation works; one about no single type in the namespace Mathlib would use for its subject.
A declaration in `FourierMukai/ForStacks/` lives in AxiomMath's namespaces by the same rule.  No
name may exist in Mathlib or AxiomMath already: a clash is a sign of duplication.  The rest of
the library is in `FourierMukai.<Subject>`, after the subject's top-level directory; a structure,
class or inductive `S` defined there has its API in `FourierMukai.<Subject>.S`.  A declaration
goes in `ForMathlib/` exactly when it uses none of the library's own notions and its first
explicit argument is a Mathlib type, in `ForStacks/` likewise for an AxiomMath type.  No
namespace is named after a source.

**Statements and definitions.**

- **No theorem as a hypothesis** (hard rule 2): a hypothesis is a mathematical assumption (an
  object, a property, an instance).  Hypotheses are not bundled into structures (`…Data`,
  `…Hypotheses`); use separate arguments, or a class for a property instance search should
  find.  A structure is right for a mathematical object with a name in the literature (a
  recollement, a t-structure); each has an example in `FourierMukaiExamples`, and no field is a
  result that could be proved.
- **API.**  A definition comes with the lemmas that characterize it (`@[simps]`, or by hand), in
  its own file; other files use those lemmas, not its body (no `unfold`, `delta`, `show` or
  `rfl` that relies on the body).
- Arguments left of the colon when the proof would introduce them; binder types explicit; the
  return type of every declaration given.  Hypotheses are not conjunctions, and rarely
  disjunctions; `≠` in hypotheses and `<` in conclusions; Mathlib's normal forms.
- `def` by default; `abbrev` only for an abbreviation whose unfolding is intended, with the
  reason in its docstring; `irreducible_def` only with a documented profiling need.  Avoid
  `nonrec` and numeric projections (`.1`, `.2`) except on `Prod`, `And`, `Iff`, `Sigma`.
- Attributes where Mathlib would put them: `@[simp]`, `@[ext]`, `@[simps]`, `@[reassoc]`,
  `@[to_additive]`, `@[to_dual]`.

## Repetition Means Missing API

If the same boilerplate appears across independent proofs, the problem is a missing lemma or
simp attribute, not verbose syntax.  Before a mechanical replacement across files, ask why every
proof needs that code, and fix the cause: add the lemma, register the simp attribute, fill the
API gap.  For a new simp lemma, check the simp-normal form the goal is actually in after the
existing lemmas fire, write the lemma for that form, and test it in a real proof.

## Instance Design

If you name an instance to pass it with `@`, the typeclass design is wrong: the synthesizer
cannot find it, so callers will not either.  Composed functions (`Q.of ∘ f`) and eta-expanded
forms (`fun X => f X`) are bad typeclass keys: use one form, or an explicit argument.  An
instance needed in one or two places is better a plain argument.  Instances and structure values
use `where`; named instances are `instFoo…`; every field of a `structure` or `class` has a
docstring.

## Files and Documentation

This follows Mathlib's style guide (<https://mathlib.org/contribute/style.html>), documentation
requirements (<https://mathlib.org/contribute/doc.html>) and, for docstrings, the section "API
Reference Documentation" of Lean's style guide; where this file is silent, those pages decide.

- **Header**, exactly (the year is the year the file is created), then the imports,
  alphabetical and minimal (`#min_imports`):

  ```lean
  /-
  Copyright (c) 2026 Pat Lank. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Pat Lank
  -/
  ```

- **Module system.**  The library moves to Lean's module system in one mechanical pass over all
  files (AxiomMath's files are modules already): `module` after the header, `public import`s,
  then `import`s, and `@[expose] public section` for definitions other files unfold, as in
  Mathlib.  Until that pass no file starts with `module`.
- **Module docstring** after the imports: a title (`# …`), a summary, then the sections that
  apply, in this order: `## Main definitions`, `## Main results`, `## Notation`,
  `## Implementation notes`, `## References`, `## Tags`.
- **File names** are `UpperCamelCase` and name the subject, never a result number, a section, a
  paper or a task; `Preprints/<KEY>.lean` are the one exception.  One subject per file; a file is
  split before it reaches 1 500 lines.  A new module goes into its root import file, with an
  `#print axioms` line in the audit file; headline results are pinned in the statement checks.
- **Proof layout.**  `:= by` at the end of the statement line; continuation lines of a statement
  indented 4 spaces, the proof 2; one tactic per line, except short sequences of one idea;
  focusing dots `·`; no blank lines inside a declaration; aim for at most 30 lines and split at
  natural intermediate statements; `fun x ↦` (not `λ`), `<|` (not `$`); `calc` relations
  aligned.
- **Docstrings.**  Every definition, structure, class, named instance and main theorem has one,
  written as mathematics for a human reader: what the declaration states or constructs, not how
  the proof goes.  It stands alone (no "above", "this file"), opens with a summary (a noun phrase
  for a definition, the statement in words for a theorem), and does not narrate history or boast
  ("axiom-free").  Code in backticks, mathematics in `$…$`.
- **References**: `[Key]` with the key registered in `sources.toml`, cited precisely
  ("[GL26, Lemma 2.21]").  A declaration whose proof rests on an AxiomMath theorem names it and
  its Stacks tag in the docstring.

## Sources and Tags

- The sources formalized are registered in `sources.toml` (key, authors, title, identifiers, the
  version formalized, and for a preprint `tex`, its TeX in `manuscripts/`).  Only the
  orchestrator writes in `manuscripts/`, with a version the maintainer supplies.
- Every result of a source carries a tag on its declaration, as Mathlib tags Stacks results:
  `@[paper GL26 "lem:left_adjoint"]`, optionally with a third string for a part or a variant;
  a source without TeX labels is tagged by number (`@[paper ST01 "2.10"]`).  Stacks results
  carry `@[stacks XXXX]`.
- Exactly one declaration per tag (and part) is the source's result, in the file of its subject.
  Its docstring begins with the number and label (`**Lemma 7.4** (`lem:morph_adj`)`), quotes the
  printed statement in a paragraph `Source statement: …`, and says how the two relate when they
  differ.
- `scripts/source_table.py` reads the numbered results from the TeX (numbers as LaTeX prints
  them, labels, a fingerprint of each statement); `scripts/tags.py` checks the tags against them
  and generates `results/COVERAGE.md`'s companions.  Cite results by number **and** TeX label.
  On a new version, `scripts/source_table.py OLD.tex NEW.tex` lists the results added, removed,
  renumbered and reworded; a reworded result's statement is read again against the new text.

## Architecture

The repository root is this Lake package; AxiomMath/Stacks
(<https://github.com/AxiomMath/Stacks>, Apache-2.0) is `StacksProject/`, a path dependency
merged from the remote `upstream` (`git merge -Xsubtree=StacksProject`).  Nothing outside the
repository is fetched except Mathlib.  The layout (`FORMALIZATION.md` maps each subject folder
to the sections of the preprints):

```
FourierMukai/                      the library, one folder per subject
  ForMathlib/                      general results at Mathlib's paths and in its namespaces
  ForStacks/                       general results about AxiomMath's definitions, at its paths
                                   and in its namespaces (candidates for upstream)
  CategoricalPreliminaries/        generation, mates, the 2-category of triangulated categories
  AlgebraicSpace/  IntegralTransform/  Duality/
                                   derived categories of algebraic spaces; kernels and
                                   integral transforms; Grothendieck duality
  Perfectness/  RelativelyPerfect/  RelativelyQuasiPerfect/
  BaseChange/  Mates/  Reflexivity/  Equivalence/  Openness/  PreferredEquivalence/
  Invariance/                      Fourier–Mukai partnerships and their invariants
  SingularityCategory/             singularity categories
  WeakApproximability/             weak approximability and gluing
  Examples/                        the identity, spherical twists, elliptic fibrations
FourierMukai.lean                  root of the modules on Mathlib alone (the default target)
FourierMukaiSpaces.lean            root of the modules on AxiomMath's algebraic spaces
FourierMukaiFull.lean              root of the whole library
Preprints/                         `<KEY>.lean`: each numbered result of a preprint, stated against
                                   the `Defs.lean` files, for the comparator; `Spaces/<KEY>.lean`
                                   (and `Full/`): those whose proofs need AxiomMath's tiers;
                                   `<KEY>.todo`: the results not stated yet, with the reason
FourierMukaiExamples/              examples and non-vacuity instances; no library module imports it
FourierMukaiTest/                  statement pins, the axiom audit, tests (`lake test`);
                                   `Comparator/<KEY>.lean` (and `Comparator/Spaces/<KEY>.lean`):
                                   the comparator's solutions
comparator/                        `<KEY>.json` (and `Spaces/<KEY>.json`): the configuration of the
                                   comparator for one preprint (and tier)
StacksProject/                     AxiomMath/Stacks, with the corrections of hard rule 8
manuscripts/  results/  scripts/  ci/  artifacts/  coordination/  sources.toml
```

- Seven libraries: `FourierMukai`, `FourierMukaiExamples`, `FourierMukaiTest`, and, not default
  targets, `Preprints` and `FourierMukaiComparator` (the Mathlib-tier challenges and solutions,
  listed one by one in `lakefile.toml`), `PreprintsSpaces` and `FourierMukaiComparatorSpaces`
  (the second tier's, `Preprints/Spaces/` and `FourierMukaiTest/Comparator/Spaces/`); a third
  tier's pair is added with its first statement.  Files named by subject; no directory, file or namespace of
  `FourierMukai/` is named after a source.  A folder is created when its first module is.
- **Tiers.**  `FourierMukai` has three root files, one per tier, and each module is imported by
  the root of the lowest tier it fits: Mathlib alone (`FourierMukai.lean`); the AxiomMath
  modules of `scripts/axiommath/spaces-imports.txt` (`FourierMukaiSpaces.lean`); the rest of
  AxiomMath (`FourierMukaiFull.lean`).  In the current code, an AxiomMath theorem beyond the
  second tier is a hypothesis `…Input` of a module of that tier, in a file `…Inputs.lean`, and
  the twin module `…Discharge.lean` of the third tier proves it from AxiomMath; wave A removes
  these premises (hard rule 2).
- Each subject directory has a `Defs.lean` with the definitions the preprints' statements use,
  and only what they need.  `Preprints/<KEY>.lean` states every numbered result with `sorry`,
  importing only Mathlib, AxiomMath and these files; Lake's comparator checks that each is
  proved by the library's theorem with no axiom beyond the three standard ones.  It takes one
  challenge module and one solution module per configuration, so each preprint has its own,
  `comparator/<KEY>.json`, with the solution `FourierMukaiTest/Comparator/<KEY>.lean`, which
  proves each statement by one application of the tagged theorem.  A statement whose proof needs
  AxiomMath is in the challenge of its tier instead, `Preprints/Spaces/<KEY>.lean` with
  `comparator/Spaces/<KEY>.json` and `FourierMukaiTest/Comparator/Spaces/<KEY>.lean` (and
  `Full/`), which `scripts/verify_all.sh` runs outside `--ci` (with `--full`); a result is stated
  in one tier's challenge.  A result not stated yet is a
  line of `Preprints/<KEY>.todo` (its label, and the reason: "open", "ready", or "after stage n"
  of wave A; `scripts/check_preprints.py --help` defines them).  A change to a `Defs.lean` is a change to the trusted base.
- The current code is in `FourierMukai/`, by subject; `FourierMukai/Statements/` gathers the
  headline statements that `FourierMukaiTest/StatementCheck*.lean` pins.  `Preprints/` states
  the results of [LP26] on Mathlib alone, against `FourierMukai/WeakApproximability/Defs.lean`, and
  results of [GL26] on Mathlib alone, against `FourierMukai/CategoricalPreliminaries/Defs.lean`.
  Still to come: `ForMathlib/`, `ForStacks/`, the other `Defs.lean` files and statements of
  `Preprints/` (`Preprints/<KEY>.todo` lists them), `FourierMukaiExamples/` (the examples and non-vacuity instances are in `FourierMukai/` for now), and the removal of
  the older layer `FourierMukai/Scheme/` (its use is measured in `artifacts/scheme-usage/`).

**What is checked by whom.**  Everything the library uses from AxiomMath is verified and checked,
as its own code is.  Lean's kernel checks every proof, ours and AxiomMath's, when it compiles the
sources; a compiled file built elsewhere is not trusted without a kernel re-check (the
comparator, or `lean4checker`), and the axiom audits show that no result rests on a `sorry` or an
axiom of AxiomMath.  What a proof cannot check is the meaning of the definitions the statements
use (the trusted base): each is read against the mathematics, AxiomMath's against the Stacks
Project, and the reading is recorded in `results/AXIOMMATH_MAP.md` for the maintainer to
confirm.  AxiomMath's `StacksCore` is reviewed by AxiomMath; `StacksFrontier` is written by AI
agents and not yet reviewed, so the review of its definitions in the trusted base is this
project's.

## Verification Before Anything Is Called Proved

1. the module compiles at the repository root, exit 0;
2. no `error` in the output, and no new finding of the checks;
3. no `sorryAx`; axioms within `propext`, `Classical.choice`, `Quot.sound` (flatten wrapped
   `depends on axioms` lines first);
4. the proof is read, and the statement is read against the manuscript (hard rule 3);
5. **non-vacuity**: every hypothesis-carrying notion is shown satisfiable (an instance, or the
   zero object where meaningful).  Compactness is `RelativeWeakApprox.IsCompactAb`;
6. the whole library builds;
7. the statement checks pass.

Report the outcome of each step; say which were skipped.

## Checks

New and changed code passes every check below, and a merge is blocked by any new finding.
Findings in older code are recorded in baselines, which only shrink.  One kind of line is added
for a new file: Lean's warning that an import is "designed for use with the module system", which
a new file importing Mathlib cannot avoid before the module-system pass ("Files and
Documentation"); the orchestrator adds the line, and that pass removes all lines of the kind.
When every baseline is empty, every library builds with `warningAsError = true`.  The checks run
in CI (`ci/ci.yml`) and locally with the same commands; `/mathlib-review` (`.claude/commands/`)
reviews a change
against this file, and the `improve` skill (`.claude/skills/improve/`) golfs proofs.

| Check | Command | Covers | State |
|---|---|---|---|
| Build | `lake build`, then `scripts/check_gates.py --log <log>` | errors; the build warnings, among them Mathlib's standard syntax linters (line length 100, flexible tactics, unused variables, …) | in CI, blocking; baseline `scripts/gates-baseline.txt` |
| Environment linters | `lake exe runLinter` | `docBlame`, `unusedArguments`, `simpNF`, `defsWithUnderscore`, … on the default library | in CI, blocking; baseline `scripts/nolints.json` |
| Text linters | `lake exe lint-style FourierMukai FourierMukaiSpaces FourierMukaiFull` | Unicode allow-list, … | in CI, blocking; baseline `scripts/nolints-style.txt` |
| Patterns | `python3 .claude/skills/improve/check_patterns.py <file>` | `push_neg`, `:= by exact`, consecutive `rw`, long lines, … | by hand |
| End-to-end | `scripts/verify_all.sh --ci` | the build; the gates; the axiom audits; no `sorry`, `axiom`, `native_decide` or `unsafe` (`scripts/verify_sources.py`); the pinned statements; the comparator; the statement vocabulary; the tags | in CI, blocking |
| Renames | `scripts/check_renames.py` | a renaming changes names only | in CI (self-test) and every renaming task |
| Tags | `scripts/tags.py`, `scripts/source_table.py` | the tags against the numbered results of the TeX | in CI |
| Comparator | `lake comparator --config comparator/<KEY>.json` for each file of `comparator/` (Lake's own; it needs `bubblewrap`), in `scripts/verify_all.sh`; `comparator/Spaces/` outside `--ci`, `comparator/Full/` with `--full` | each statement of `Preprints/<KEY>.lean` (and of its tier files) is proved by the library's theorem, with the three standard axioms only | in CI (the Mathlib tier), blocking |
| Statement vocabulary | `scripts/check_preprints.py` (`--self-test`) | `Preprints/` imports only Mathlib, AxiomMath and `Defs.lean` files, which hold no theorem; `comparator/` names exactly the theorems of `Preprints/`, tier by tier, and `lakefile.toml` the Mathlib-tier modules; every numbered result of a source in progress is stated in one tier or in `Preprints/<KEY>.todo` | in CI, blocking |
| Tests | `lake test` | `FourierMukaiTest`: the statement check, and the `#guard_msgs` examples to come | in CI |
| Root imports, headers, layers | `scripts/check_gates.py` | each module imported by one root; headers and module docstrings; imports follow "Architecture"; no unknown top-level entry | in CI, blocking; baseline `scripts/gates-baseline.txt` |
| Names and namespaces | a script in `scripts/` | no number, paper, tag, task or status words; the namespace rules | to be added |
| Transition switches, file length | `scripts/check_gates.py` | `set_option backward.…`, `allowUnsafeReducibility`, `maxHeartbeats`, files over 1 500 lines: counts only fall | in CI, blocking; baseline `scripts/gates-baseline.txt` |

## Git and the Swarm

- **Repositories.**  The work happens in a private working repository, which holds the full
  history and `coordination/`.  The public repository `lankp/Formalization-Project` receives
  verified states of `main` without `coordination/`, published by the orchestrator; nothing else
  is pushed there, and work is never based on it.
- **Branches.**  `main` is the permanent branch; `interim/waveA` is kept for reference.
  Workers use the fixed branches `worker/1` … `worker/5`, each reset to `main` at the start of a
  task.  Work reaches `main` through a pull request whose CI checks must pass; only the
  orchestrator merges, after the seven steps on the merged tree.
- A worker touches only the files its brief names (plus import lines and audits), pushes
  verified pieces as it goes (`git -c push.negotiate=true push -u origin worker/<n>`), and ends
  by opening a pull request into `main` whose description is its report.  It does not edit
  `results/COVERAGE.md`, `manuscripts/` or `coordination/`.
- **Lean, Mathlib and AxiomMath** move together: their versions are AxiomMath's, and change when
  the orchestrator merges `upstream` (`coordination/ORCHESTRATOR.md`, item 13): `lean-toolchain`
  equals `StacksProject/lean-toolchain`, and the Mathlib revision in `lakefile.toml` and
  `lake-manifest.json` equals `StacksProject/lake-manifest.json`'s.
- **Usage.**  At most six sessions work at once, the verifier included; a session stopped by a
  usage limit waits and is resumed after the reset.

## Reporting & Documentation

- Audits include the actual declarations and the proposed text, not just paths and line
  numbers, and quote the source rather than paraphrase it.  Audit notes go to `artifacts/`.
- **Documentation describes the current state only**, in the present tense: no history, no
  dates of decisions (git keeps them, and the commit messages give the reasons).  Every
  Markdown file is brought up to date after each finished task, and what is outdated, repeated
  or no longer needed is removed.  `python3 scripts/check_docs.py` reports no problem.
