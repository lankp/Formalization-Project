---
name: improve
description: "Improve Lean proofs: style, readability, and golfing. Use when asked to improve, golf, compress, shorten, or clean up Lean proofs."
paths:
  - "**/*.lean"
---

# Improve Lean proofs

Adapted from BridgelandStability (<https://github.com/mattrobball/BridgelandStability>, Apache-2.0),
`.claude/skills/improve/`.  `AGENTS.md` has the rules: a proof changed here keeps its statement (hard rule 4).

## Verification

- After each edit: `lake env lean <file.lean>` (its imports must be built).
- Before the commit: `lake build` or the target of the file's tier, `scripts/lint_tiers.sh` (`--first` or
  `--spaces` for the lower tiers), `scripts/lint_style.sh`, `scripts/check_statements.sh`.  Read the output: a new
  warning means revert.

## The whole file first

1. **Duplicated proofs.**  Two proofs that differ only in the lemma applied: extract a helper with a parameter.
   Symmetric cases: `wlog`, or `suffices` with the common proof.  Branches with one conclusion: a `have` that
   contains the `by_cases`.
2. **Known lemmas.**  Replace helpers by lemmas of Mathlib or AxiomMath (`git grep` in `library/` and
   `.lake/packages/mathlib`, `exact?`), and derive lemmas from their neighbours.
3. **Patterns.**  `python3 "${CLAUDE_SKILL_DIR}/check_patterns.py" <file.lean>` finds what is mechanical; fix all of it.

## Then each declaration

| Before | After |
|---|---|
| `ext x; rfl` | `rfl` |
| `simp; rfl` | `simp` |
| `constructor; exact h1; exact h2` | `exact ⟨h1, h2⟩` |
| `apply f; exact h` | `exact f h` |
| `:= by exact t` | `:= t` |
| `have h := X; exact h.foo` | `exact X.foo` |
| `calc a ≤ b := h1; _ ≤ c := h2` | `le_trans h1 h2` |
| `unfold foo; rw [if_pos h1]; rw [if_neg h2]` | `simp only [foo, h1, h2]` |

- `linear_combination` for a goal that ends in `ring` and needs hypotheses; not for a `Prop` or `ofReal` casts.
- `fun_prop` for continuity and differentiability, `gcongr` for monotonicity, `field` for denominators,
  `push_cast; ring` for casts, `nlinarith [hint]` for nonlinear inequalities.
- `grind` often makes the `rw`, `congr 1` or `simp` before it superfluous.  It uses symmetry by itself.  It can
  time out in a large context: keep the lemma apart.  `AGENTS.md`, "Tactic Selection", says where it is not used.
- Remove unused parameters, and their arguments in the callers.
- One line saved is worth it only if the change is without risk or makes the proof clearer or faster.

## Not without checking the file

- `rw [...]; exact t` to `rwa [...]`: only for a local hypothesis `t`.
- `show T from inferInstance` to `inferInstance`: the type may be needed to find the instance.
- Naturality squares, mates and shifts do not get shorter without a new lemma: add it.
