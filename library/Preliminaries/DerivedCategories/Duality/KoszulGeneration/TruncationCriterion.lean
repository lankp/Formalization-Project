/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/KoszulGeneration/TruncationCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle

/-!
# Isomorphisms after truncation in a derived category

## Main results

* `DCAG.DerivedTruncation.isIso_truncLE_map_iff_forall_isIso_homologyMap`: the morphism `τ_{≤ a} φ`
  is an isomorphism if and only if `Hⁱ(φ)` is an isomorphism for all `i ≤ a`.
* `DCAG.DerivedTruncation.subsingleton_hom_rightAdjoint_obj_of_isZero`: if `L ⊣ R` and `L(X) = 0`,
  then there is at most one morphism `X ⟶ R(Y)`.

Both are steps of the criterion [Stacks, Tag 0GEK].

## References

* [Stacks Project, Tag 0GEK](https://stacks.math.columbia.edu/tag/0GEK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CategoryTheory.Pretriangulated

namespace DCAG.DerivedTruncation

universe w v u

section Truncation

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The morphism `τ_{≤ a} φ` is an isomorphism if and only if `Hⁱ(φ)` is an isomorphism for all
`i ≤ a`. -/
theorem isIso_truncLE_map_iff_forall_isIso_homologyMap {K L : DerivedCategory C} (φ : K ⟶ L)
    (a : ℤ) :
    IsIso ((DerivedCategory.TStructure.t.truncLE a).map φ) ↔
      ∀ i : ℤ, i ≤ a → IsIso ((DerivedCategory.homologyFunctor C i).map φ) := by
  have hsq (i : ℤ) := congrArg (DerivedCategory.homologyFunctor C i).map
    ((DerivedCategory.TStructure.t.truncLEι a).naturality φ)
  simp only [Functor.map_comp, Functor.id_map] at hsq
  have hι (M : DerivedCategory C) (i : ℤ) (hi : i ≤ a) :=
    DerivedCategory.isIso_homologyMap_truncLEι_app a i hi M
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · have := hι K i hi
    have := hι L i hi
    exact IsIso.of_isIso_fac_left (hsq i).symm
  · refine (DerivedCategory.isIso_iff _ _).2 fun i ↦ ?_
    by_cases hi : i ≤ a
    · have := hι K i hi
      have := hι L i hi
      have := h i hi
      exact IsIso.of_isIso_fac_right (hsq i)
    · exact (DerivedCategory.isZero_of_isLE _ a i (by lia)).isIso
        (DerivedCategory.isZero_of_isLE _ a i (by lia)) _

end Truncation

section Adjunction

universe v₁ v₂ u₁ u₂

variable {D : Type u₁} [Category.{v₁} D] {E : Type u₂} [Category.{v₂} E]

/-- If `L ⊣ R` and `L(X)` is a zero object, then there is at most one morphism `X ⟶ R(Y)`. -/
theorem subsingleton_hom_rightAdjoint_obj_of_isZero {L : D ⥤ E} {R : E ⥤ D} (adj : L ⊣ R)
    {X : D} (hX : IsZero (L.obj X)) (Y : E) : Subsingleton (X ⟶ R.obj Y) :=
  ⟨fun _f _g ↦ (adj.homEquiv X Y).symm.injective (hX.eq_of_src _ _)⟩

end Adjunction

end DCAG.DerivedTruncation

end
