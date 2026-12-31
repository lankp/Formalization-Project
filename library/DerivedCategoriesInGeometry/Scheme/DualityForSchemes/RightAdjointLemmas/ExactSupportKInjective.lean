/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportKInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerived
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness

/-!
# K-injective complexes and derived sheaf Hom with exact support

Let `i : Z ⟶ X` be a closed immersion of ringed spaces with `𝒪_Z` a quotient of `i⁻¹𝒪_X`. The
functor `ℋom(𝒪_Z, -)` preserves K-injective complexes, and `Rℋom(𝒪_Z, I)` is the class of
`ℋom(𝒪_Z, I)` for a K-injective complex `I`.

## Main definitions

All names are in the namespace `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces`.

* `derivedSheafHomExactSupportCochainComparison`: the natural transformation
  `ℋom(𝒪_Z, -) ⋙ Q ⟶ Q ⋙ Rℋom(𝒪_Z, -)` on complexes.
* `derivedSheafHomExactSupportKInjectiveIso`: the isomorphism for a K-injective complex.

## Main results

* `isKInjective_sheafHomExactSupport`: `ℋom(𝒪_Z, -)` preserves K-injective complexes.
* `derivedSheafHomExactSupportKInjectiveIso_natural`: the isomorphism is natural.

## References

* [Stacks Project, Tag 08BJ](https://stacks.math.columbia.edu/tag/08BJ)
* [Stacks Project, Tag 0A75](https://stacks.math.columbia.edu/tag/0A75)
* [Stacks Project, Tag 0A76](https://stacks.math.columbia.edu/tag/0A76)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})

/-- The functor `ℋom(𝒪_Z, -)` preserves K-injective complexes ([Stacks, Tag 08BJ]). -/
instance isKInjective_sheafHomExactSupport
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ (modulePushforward S.i)
    S.modulePushforwardSheafHomExactSupportAdjunction I

/-- The natural transformation from `ℋom(𝒪_Z, -)` to its derived functor is an isomorphism at a
K-injective complex. -/
instance isIso_derivedSheafHomExactSupportComparison_app
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ) [I.IsKInjective] :
    IsIso (S.derivedSheafHomExactSupportComparison.app
      ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing S.X))
        (ComplexShape.up ℤ)).obj I)) :=
  DCAG.DerivedFunctor.isIso_totalRightDerivedUnit_app_of_isKInjective
    S.sheafHomExactSupport I

/-- The natural transformation `ℋom(𝒪_Z, -) ⋙ Q ⟶ Q ⋙ Rℋom(𝒪_Z, -)` on complexes. -/
noncomputable def derivedSheafHomExactSupportCochainComparison :
    S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ S.derivedSheafHomExactSupport :=
  Functor.whiskerLeft (S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ))
      (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (structureSheafRing S.Z))).inv ≫
    Functor.whiskerRight
        (S.sheafHomExactSupport.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv
        DerivedCategory.Qh ≫
      Functor.whiskerLeft
          (HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing S.X))
            (ComplexShape.up ℤ))
          S.derivedSheafHomExactSupportComparison ≫
        Functor.whiskerRight
          (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (structureSheafRing S.X))).hom
          S.derivedSheafHomExactSupport

/-- The value of `derivedSheafHomExactSupportCochainComparison` at a complex. -/
theorem derivedSheafHomExactSupportCochainComparison_app
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ) :
    S.derivedSheafHomExactSupportCochainComparison.app I =
      (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (structureSheafRing S.Z))).inv.app
          ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
        DerivedCategory.Qh.map
            ((S.sheafHomExactSupport.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app I) ≫
          S.derivedSheafHomExactSupportComparison.app
              ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing S.X))
                (ComplexShape.up ℤ)).obj I) ≫
            S.derivedSheafHomExactSupport.map
              ((DerivedCategory.quotientCompQhIso
                (SheafOfModules.{u} (structureSheafRing S.X))).hom.app I) :=
  rfl

/-- `derivedSheafHomExactSupportCochainComparison` is an isomorphism at a K-injective complex. -/
instance isIso_derivedSheafHomExactSupportCochainComparison_app
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ) [I.IsKInjective] :
    IsIso (S.derivedSheafHomExactSupportCochainComparison.app I) := by
  rw [S.derivedSheafHomExactSupportCochainComparison_app I]
  infer_instance

/-- For a K-injective complex `I`, `Rℋom(𝒪_Z, I)` is the class of `ℋom(𝒪_Z, I)`. -/
noncomputable def derivedSheafHomExactSupportKInjectiveIso
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ) [I.IsKInjective] :
    S.derivedSheafHomExactSupport.obj (DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj
        ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  (asIso (S.derivedSheafHomExactSupportCochainComparison.app I)).symm

/-- The isomorphism `derivedSheafHomExactSupportKInjectiveIso` is natural in the complex. -/
theorem derivedSheafHomExactSupportKInjectiveIso_natural
    {I J : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ}
    [I.IsKInjective] [J.IsKInjective] (f : I ⟶ J) :
    S.derivedSheafHomExactSupport.map (DerivedCategory.Q.map f) ≫
        (S.derivedSheafHomExactSupportKInjectiveIso J).hom =
      (S.derivedSheafHomExactSupportKInjectiveIso I).hom ≫
        DerivedCategory.Q.map
          ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  have h := S.derivedSheafHomExactSupportCochainComparison.naturality f
  simp only [Functor.comp_map] at h
  change _ ≫ inv (S.derivedSheafHomExactSupportCochainComparison.app J) =
    inv (S.derivedSheafHomExactSupportCochainComparison.app I) ≫ _
  rw [IsIso.comp_inv_eq, Category.assoc, h, IsIso.inv_hom_id_assoc]

end RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

end
