/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/EquivalenceRelation/ExtensionAlongOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.GluedEtaleRelationTransition
public import Mathlib.CategoryTheory.EquivalenceRelation

/-!
# Extending an equivalence relation on an open subscheme by the diagonal

Let `j : W ⟶ V` be an open immersion of schemes and let `p₁, p₂ : Q ⟶ W` be an equivalence
relation on `W` whose reflexivity section `δ : W ⟶ Q` is an open immersion. Glueing `V` to `Q`
along `W`, which sits in `V` by `j` and in `Q` by `δ`, gives a scheme `R` with two morphisms
`t, s : R ⟶ V`: the identity on the chart `V`, and `p₁ ≫ j`, resp. `p₂ ≫ j`, on the chart `Q`.
The pair `t, s` is an equivalence relation on `V`: the relation `Q` over `W`, and the trivial
relation elsewhere. It is étale as soon as `p₁` and `p₂` are.

This is the relation `R_i` on `V_i` of the proof of absolute Noetherian approximation for
algebraic spaces, Stacks 07SU, where `Q = W_i ×_{U_i} W_i` is the kernel pair of an étale
morphism `W_i ⟶ U_i` to an algebraic space.

## Implementation notes

The four properties of an equivalence relation are checked chart by chart. Joint monicity needs
no covering at all: two morphisms into `R` which factor through charts and have the same two
components are equal, by a case distinction on the charts, the mixed case using that a point of
`Q` with equal components lies on the diagonal. Symmetry is glued from the identity of `V` and
the symmetry of `Q`. Transitivity is constructed locally on the source, where both factors lie in
charts, and the local pieces are glued along an open cover of the source; they agree on the
overlaps by joint monicity, which is
`AlgebraicGeometry.RelationExtension.exists_lift_of_locally`.

## References

* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
* [Stacks Project, Tag 01JA](https://stacks.math.columbia.edu/tag/01JA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelationExtension

variable {V W Q : Scheme.{u}} (j : W ⟶ V) [IsOpenImmersion j] (p₁ p₂ : Q ⟶ W)
  (δ : W ⟶ Q) [IsOpenImmersion δ]

variable {j p₁ p₂ δ}

/-- The chart `V` of the glueing is an open immersion. -/
instance isOpenImmersion_inl : IsOpenImmersion (pushout.inl j δ) :=
  isOpenImmersion_inl_of_isPushout (IsPushout.of_hasPushout j δ)

/-- The chart `Q` of the glueing is an open immersion. -/
instance isOpenImmersion_inr : IsOpenImmersion (pushout.inr j δ) :=
  isOpenImmersion_inr_of_isPushout (IsPushout.of_hasPushout j δ)

end AlgebraicGeometry.RelationExtension

end
