# Review: Code Quality Audit

Review the changed `.lean` files against `AGENTS.md`, and Mathlib's conventions where it is silent; fix
what is found.  Adapted from BridgelandStability (<https://github.com/mattrobball/BridgelandStability>,
Apache-2.0), `.claude/commands/mathlib-review.md`.

Never change a pinned statement or a tag while fixing: report the finding (hard rule 4).  Files of
`StacksProject/` change only where the brief names them (hard rule 8).

## Phase 1: Identify changes

`git diff` (`git diff HEAD` with staged changes) gives the changed files; with none, take the
`.lean` files edited earlier in the conversation.  Keep only `.lean` files, and read each in full.

## Phase 2: Four review agents in parallel

Launch the four agents in one message.  Give each the diff and the full changed files, and tell it
to read `AGENTS.md` first.  Each reports file, line, issue and fix.

**Agent 1, style and naming**: `AGENTS.md`, "Naming & API Design" (names, namespaces, no
deprecated alias) and the proof layout of "Files and Documentation"; Mathlib's formatting (lines
over 100 characters, spacing, `↦` in `fun`, no `$` or `λ`, no `;` chains where lines are meant);
Mathlib's symbol dictionary in names (`add`, `mul`, `mem`, `le` before `ge`); American spelling;
no `aux` in public names; `Type*`.

**Agent 2, documentation and files**: `AGENTS.md`, "Files and Documentation" and "Sources and
Tags": the exact header with no blank line before the imports; the module docstring and its
sections (Markdown lines indented by 2); docstrings on every definition, structure, class, named
instance and main theorem, as full sentences with named theorems in bold; a tagged result's
docstring opening with number and label and quoting `Source statement:`; AxiomMath theorems named
with their Stacks tag; `/-! ### … -/` section headers; files near 1 000 lines split before 1 500;
misplaced declarations (`#find_home`); heavy, missing or creeping imports; duplicated `open`s.

**Agent 3, proofs and tactics**: `AGENTS.md`, "Tactic Selection" and "No Elaboration Hacks";
proofs over about 30 lines or `have` blocks that should be lemmas; `by exact` where a term
suffices; `rw [h]; assumption` (`rwa`), `refine` then `exact`; data built by tactics; missed
`gcongr`, `positivity`, `fun_prop`; `erw` or `rfl` after `simp`/`rw` (a missing API lemma); body
unfolding of another file's definition; missing `@[simp]`, `@[ext]`, `@[gcongr]`, `@[simps]`,
`@[reassoc]`; simp lemmas not in simp-normal form; avoidable `noncomputable`.  Correctness: any
`sorry`, axiom, `native_decide` or `unsafe`; a theorem taken as a hypothesis (hard rule 2); a
hypothesis-carrying notion without a non-vacuity witness (verification step 5).

**Agent 4, generality and reuse**: `AGENTS.md`, principle 7 and hard rule 5.  For each definition:
can it be decomposed into pieces each with mathematical meaning and good integration (instances,
simp, existing API)?  A `def : Prop` always used as an assumption should be a class; a field
determined by others should be a derived `def`; a composite of universal properties should expose
each lift.  Typeclass assumptions stronger than the proof needs (`Ring` for `Semiring`, `Fintype`
for `Finite`, needless `Nonempty`); concrete types where an abstract structure works; incomplete
API (missing `_iff`, `_comm`, `_assoc`, iso without hom); useful `private` helpers; equivalent
forms without a simp lemma choosing one.  What Mathlib or AxiomMath already has (search
`.lake/packages/mathlib`, `StacksProject/`); a notion defined twice here; a general result about
their types outside `ForMathlib/` or `ForStacks/`.  A generalization that does not come for free
is a row of `results/TODO.md`, not part of this change.

## Phase 3: Fix

1. Fix each finding in the files; skip a false positive with a note.
2. At the repository root: `lake build` (or the changed files' library), then
   `lake exe runLinter <Module>` for each changed module, `scripts/lint_style.sh`, and
   `scripts/check_statements.sh` to confirm no pin changed.  Fix what they report.
3. Summarize the fixes by category, and list the findings left for the orchestrator; or confirm
   the code was clean.
