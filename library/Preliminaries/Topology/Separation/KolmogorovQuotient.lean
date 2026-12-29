/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Separation/KolmogorovQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.Separation.Basic

/-!
# Kolmogorov quotients by a relation with finite fibres (Stacks 06NA)

Stacks 06NA concerns continuous maps `s t : R → U` and `π : U → X` of topological spaces such
that (1) `π` is open, (2) `U` is sober, (3) both `s` and `t` have finite fibres,
(4) generalizations lift along `s` and `t`, and (5) the image of `(t, s) : R → U × U` is an
equivalence relation on `U` of which `X` is the quotient as a set; the conclusion is that `X` is
Kolmogorov, i.e. `T0Space X`.

`Topology.t0Space_of_isOpenMap_of_finite_fibres` below proves a statement strictly stronger than
06NA, and the deviation is deliberate. Of the five source hypotheses it retains only (1), the
finite-fibre condition on `t`, and (5) — the last recorded concretely as surjectivity of `π`
together with `π u = π u' ↔ Function.SourceTargetRel s t u u'`, which says exactly that `X` is
the quotient of `U` by the relation cut out by `(t, s)`. Three hypotheses are absent: soberness
of `U` (2) is weakened to `T0Space U`, finiteness of fibres (3) is demanded of `t` only and not
of `s`, and "generalizations lift along `s`, `t`" (4) is dropped outright. Continuity of `s` and
`t` is never used either, so `R` carries no topology at all here.

Nothing is lost by dropping them because the proof does not follow the source. Stacks uses
soberness and the lifting of generalizations to compare the closures of the finitely many lifts
of a point of `X`. Here openness of `π` alone lifts a specialization `π u ⤳ π v` to a
specialization `u₁ ⤳ v` with `u₁` in the `π`-fibre of `u`
(`Topology.exists_specializes_of_specializes_map`), and the `π`-fibres are finite because the
fibre over `π u` is contained in `s '' (t ⁻¹' {u})`
(`Topology.finite_preimage_singleton_of_sourceTargetRel`), so only the finite fibres of `t` are
needed. For two inseparable points of `X`, iterating the lifting produces two interleaved
specialization chains `u₀ ⟵ v₁ ⟵ u₁ ⟵ v₂ ⟵ ⋯` of lifts, staying inside the two finite fibres.
In a `T0Space` the specialization preorder is antisymmetric, so the chain of lifts of the first
point is eventually constant (`Topology.exists_eventually_const_of_specializes_seq`); at an index
`N` where it has stabilized, `u_N` and `v_{N+1}` specialize to one another, hence are equal, and
so the two points of `X` share a lift and coincide.
-/

@[expose] public section

open Set

namespace Function

/-- The relation on `U` cut out by the image of `(t, s) : R → U × U`: two points are related
when some `r : R` has `t r` as its first and `s r` as its second coordinate. In Stacks 06NA this
is the relation whose quotient is the space `X`. -/
def SourceTargetRel {R U : Type*} (s t : R → U) (u u' : U) : Prop :=
  ∃ r : R, t r = u ∧ s r = u'

end Function
