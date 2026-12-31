/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/ExactInclusionDerivedAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints

/-!
# The derived adjunction of an exact functor and its right adjoint

Let `ι : 𝒜 ⥤ ℳ` be an exact functor of abelian categories with a right adjoint `Q`, and `R` a right
derived functor of `Q` with unit `β`.  In the main example `ι` is the inclusion of the
quasi-coherent modules into the modules, and `R` the derived coherator.

## Main definitions

* `DCAG.DerivedCoherator.inclusionDerivedAdjunction`: the adjunction `D(ι) ⊣ R`.

## Main results

* `DCAG.DerivedCoherator.inclusionDerivedAdjunction_unit_fac_app`: the unit of this adjunction on
  complexes.
* `DCAG.DerivedCoherator.isIso_inclusionDerivedAdjunction_unit_app_iff`: for `ι` fully faithful, it
  is invertible at `K` if and only if `β` is invertible at `ι(K)`.

## References

* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.DerivedCoherator

variable {𝒜 ℳ : Type*} [Category* 𝒜] [Category* ℳ] [Abelian 𝒜] [Abelian ℳ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℳ]
  (ι : 𝒜 ⥤ ℳ) [ι.Additive] [PreservesFiniteLimits ι] [PreservesFiniteColimits ι]
  {Q : ℳ ⥤ 𝒜} [Q.Additive] (adj : ι ⊣ Q)
  (R : DerivedCategory ℳ ⥤ DerivedCategory 𝒜)
  (β : Q.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ R)
  [R.IsRightDerivedFunctor β (HomotopyCategory.quasiIso ℳ (ComplexShape.up ℤ))]
  [ι.mapDerivedCategory.IsLeftAdjoint]

/-- `D(ι)` is a left derived functor of `ι`. -/
instance mapDerivedCategory_isLeftDerivedFunctor :
    ι.mapDerivedCategory.IsLeftDerivedFunctor ι.mapDerivedCategoryFactorsh.hom
      (HomotopyCategory.quasiIso 𝒜 (ComplexShape.up ℤ)) :=
  Functor.isLeftDerivedFunctor_of_inverts _ _ _

/-- `D(ι) ⋙ R` is a left derived functor of `ι ⋙ Qh ⋙ R`. -/
instance mapDerivedCategory_comp_isLeftDerivedFunctor :
    (ι.mapDerivedCategory ⋙ R).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight ι.mapDerivedCategoryFactorsh.hom R)
      (HomotopyCategory.quasiIso 𝒜 (ComplexShape.up ℤ)) :=
  Functor.isLeftDerivedFunctor_of_inverts _ _
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ι.mapDerivedCategoryFactorsh R)

/-- The adjunction `D(ι) ⊣ R` for an exact functor `ι` with right adjoint `Q` and a right derived
functor `R` of `Q`, if `D(ι)` has a right adjoint. -/
def inclusionDerivedAdjunction : ι.mapDerivedCategory ⊣ R :=
  (adj.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ)).derived
    (HomotopyCategory.quasiIso 𝒜 (ComplexShape.up ℤ))
    (HomotopyCategory.quasiIso ℳ (ComplexShape.up ℤ)) ι.mapDerivedCategoryFactorsh.hom β

/-- The composition `K ⟶ R(D(ι)(K)) ≅ R(ι(K))` of the unit of `D(ι) ⊣ R` is `K ⟶ Q(ι(K)) ⟶ R(ι(K))`,
the unit of `ι ⊣ Q` followed by `β`. -/
lemma inclusionDerivedAdjunction_unit_fac_app (K : HomotopyCategory 𝒜 (ComplexShape.up ℤ)) :
    (inclusionDerivedAdjunction ι adj R β).unit.app (DerivedCategory.Qh.obj K) ≫
        R.map (ι.mapDerivedCategoryFactorsh.hom.app K) =
      DerivedCategory.Qh.map
          ((adj.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ)).unit.app K) ≫
        β.app ((ι.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) :=
  Adjunction.derivedη_fac_app (adj.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ))
    (HomotopyCategory.quasiIso 𝒜 (ComplexShape.up ℤ)) ι.mapDerivedCategoryFactorsh.hom β K

variable [ι.Full] [ι.Faithful]

omit [HasDerivedCategory 𝒜] [HasDerivedCategory ℳ] [PreservesFiniteLimits ι]
  [PreservesFiniteColimits ι] [ι.mapDerivedCategory.IsLeftAdjoint] in
/-- For `ι` fully faithful, the unit of the adjunction of `ι` and `Q` on homotopy categories is an
isomorphism. -/
lemma isIso_mapHomotopyCategoryAdjunction_unit_app
    (K : HomotopyCategory 𝒜 (ComplexShape.up ℤ)) :
    IsIso ((adj.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ)).unit.app K) := by
  have : IsIso adj.unit := adj.unit_isIso_of_L_fully_faithful
  obtain ⟨K⟩ := K
  have : IsIso ((Adjunction.mapHomologicalComplexAdjunction adj
      (ComplexShape.up ℤ)).unit.app K) := by
    have : ∀ n, IsIso (((Adjunction.mapHomologicalComplexAdjunction adj
        (ComplexShape.up ℤ)).unit.app K).f n) := fun n ↦ by
      rw [Adjunction.mapHomologicalComplexAdjunction_unit_app_f]
      infer_instance
    exact HomologicalComplex.Hom.isIso_of_components _
  exact Functor.map_isIso (HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ))
    ((Adjunction.mapHomologicalComplexAdjunction adj (ComplexShape.up ℤ)).unit.app K)

/-- For `ι` fully faithful, the unit of `D(ι) ⊣ R` is an isomorphism at a complex `K` if and only if
`β` is one at `ι(K)`. -/
lemma isIso_inclusionDerivedAdjunction_unit_app_iff
    (K : HomotopyCategory 𝒜 (ComplexShape.up ℤ)) :
    IsIso ((inclusionDerivedAdjunction ι adj R β).unit.app (DerivedCategory.Qh.obj K)) ↔
      IsIso (β.app ((ι.mapHomotopyCategory (ComplexShape.up ℤ)).obj K)) := by
  have := isIso_mapHomotopyCategoryAdjunction_unit_app ι adj K
  rw [← isIso_comp_right_iff _ (R.map (ι.mapDerivedCategoryFactorsh.hom.app K)),
    inclusionDerivedAdjunction_unit_fac_app, isIso_comp_left_iff]

/-- For `ι` fully faithful, the unit of `D(ι) ⊣ R` is an isomorphism if `β` is one at `ι(K)` for
every complex `K` of `𝒜`. -/
lemma isIso_inclusionDerivedAdjunction_unit
    (h : ∀ K : HomotopyCategory 𝒜 (ComplexShape.up ℤ),
      IsIso (β.app ((ι.mapHomotopyCategory (ComplexShape.up ℤ)).obj K))) :
    IsIso (inclusionDerivedAdjunction ι adj R β).unit := by
  have hD : ∀ D : DerivedCategory 𝒜,
      IsIso ((inclusionDerivedAdjunction ι adj R β).unit.app D) := fun D ↦ by
    have := (isIso_inclusionDerivedAdjunction_unit_app_iff ι adj R β
      (DerivedCategory.Qh.objPreimage D)).2 (h _)
    exact (NatTrans.isIso_app_iff_of_iso _ (DerivedCategory.Qh.objObjPreimageIso D)).1 this
  exact NatIso.isIso_of_isIso_app _

end DCAG.DerivedCoherator
