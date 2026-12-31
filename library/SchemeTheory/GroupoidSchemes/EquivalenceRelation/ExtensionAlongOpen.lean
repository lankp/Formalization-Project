/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/EquivalenceRelation/ExtensionAlongOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.GluedEtaleRelationTransition
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.EquivalenceRelation

/-!
# The two charts of a glueing along an open

Let `j : W ⟶ V` and `δ : W ⟶ Q` be open immersions of schemes. The two morphisms from `V` and `Q` to
the scheme glued from them along `W`, the pushout of `j` and `δ`, are open immersions.

## References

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
