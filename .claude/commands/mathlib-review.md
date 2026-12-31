# Review of changed Lean files

Review the changed `.lean` files against `AGENTS.md`, and Mathlib's conventions where it is silent; fix
what is found.  A pinned statement or a tag is never changed: report the finding (hard rule 4).
Adapted from BridgelandStability (<https://github.com/mattrobball/BridgelandStability>, Apache-2.0),
`.claude/commands/mathlib-review.md`.

## 1. The changes

`git diff` (`git diff HEAD` with staged changes) gives the changed files; with none, take the
`.lean` files edited earlier in the conversation.  Read each in full.

## 2. Four reviews in parallel

Launch four agents in one message, each with the diff and the full changed files; each reads
`AGENTS.md` first and reports file, line, issue and fix.  Beyond the sections named, each looks for:

| Review | Sections of `AGENTS.md` | Also |
|---|---|---|
| style and names | "Naming & API Design"; proof layout in "Files and Documentation" | lines over 100 characters, spacing, `↦` in `fun`, no `$` or `λ`, no `;` chains; Mathlib's symbol names (`add`, `mul`, `mem`, `le` before `ge`); American spelling; no `aux` in public names; `Type*` |
| documentation and files | "Files and Documentation", "Sources and Tags" | no blank line between header and imports; Markdown lines indented by 2; full sentences, named theorems in bold; `/-! ### … -/` section heads; files near 1 000 lines; misplaced declarations (`#find_home`); heavy or missing imports; duplicated `open`s |
| proofs | "Tactic Selection", "No Elaboration Hacks", hard rules 1 and 2, verification step 5 | `have` blocks that should be lemmas; `rw [h]; assumption` (`rwa`), `refine` then `exact`; data built by tactics; missed `gcongr`, `positivity`, `fun_prop`; missing `@[simp]`, `@[ext]`, `@[gcongr]`, `@[simps]`, `@[reassoc]`; simp lemmas not in normal form; avoidable `noncomputable` |
| generality and reuse | principle 7, hard rule 5 | what Mathlib or AxiomMath has already; a notion defined twice; typeclass assumptions stronger than needed (`Ring` for `Semiring`, `Fintype` for `Finite`, needless `Nonempty`); a `def : Prop` always used as an assumption, which should be a class; a field determined by others; incomplete API (`_iff`, `_comm`, `_assoc`, an iso without its hom); useful `private` helpers; a general result in a later part than its content |

A generalization that does not come for free is a row of `results/TODO.md`, not part of the change.

## 3. The fixes

1. Fix each finding; skip a false positive with a note.
2. `lake build` (or the library of the changed files), `lake exe runLinter <Module>` for each changed module,
   `scripts/lint_style.sh` and `scripts/check_statements.sh`.  Fix what they report.
3. Summarize the fixes by category, and list the findings left for the orchestrator; or confirm
   that the code was clean.
