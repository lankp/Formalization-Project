/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/ModelComparisonTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModel
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparison
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback

/-!
# Derived functors and the comparison of two derived categories

Let `C` be a Grothendieck abelian category that is locally small in the universe `w`. The
equivalence `DCAG.Injectives.grothendieckModelEquiv` compares its standard derived category with
that with morphisms in `w`. This file shows that total derived functors correspond to each other
under such equivalences, and applies this to the derived direct and inverse image of a morphism of
ringed spaces.

## Main definitions

* `DCAG.DerivedModel.shrinkComparisonQhIso`: the equivalence commutes with the localization functors
  of the homotopy category.
* `DCAG.DerivedModel.schemeModulesComparison`: the equivalence for modules on a scheme.
* `DCAG.DerivedModel.rightDerivedModelIso`, `leftDerivedModelIso`: total derived functors under
  equivalences of the localized category and of the target.
* `DCAG.DerivedModel.derivedPushforwardModelIso`, `derivedPullbackModelIso`: the derived direct and
  inverse image.

## Implementation notes

`Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparison` compares two arbitrary choices of the
derived category. This file names both instances everywhere, since instance search would take the
same one twice.

## References

* [Stacks Project, Tag 079Q](https://stacks.math.columbia.edu/tag/079Q)
* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
-/

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u v w

namespace DCAG.DerivedModel

/-! ### Total derived functors -/

section Derived

variable {K : Type u} [Category.{v} K] {D₁ : Type*} [Category* D₁] {D₂ : Type*} [Category* D₂]
  {E₁ : Type*} [Category* E₁] {E₂ : Type*} [Category* E₂]
  (W : MorphismProperty K)
  {L₁ : K ⥤ D₁} {L₂ : K ⥤ D₂} [L₁.IsLocalization W] [L₂.IsLocalization W]
  {G : D₁ ⥤ D₂} [G.IsEquivalence] {J : E₁ ⥤ E₂} [J.IsEquivalence]

/-- Let `G` be an equivalence that carries the localization functor `L₁` to `L₂`, and let `RF₂` be a
functor with `F₂ ⟶ L₂ ⋙ RF₂`. The induced transformation `F₂ ⟶ L₁ ⋙ G ⋙ RF₂`. -/
def transportRightDerivedUnit {F₂ : K ⥤ E₂} {RF₂ : D₂ ⥤ E₂} (α₂ : F₂ ⟶ L₂ ⋙ RF₂)
    (hG : L₁ ⋙ G ≅ L₂) : F₂ ⟶ L₁ ⋙ (G ⋙ RF₂) :=
  α₂ ≫ whiskerRight hG.inv RF₂ ≫ (Functor.associator L₁ G RF₂).hom

/-- Let `G` be an equivalence that carries `L₁` to `L₂`. If `RF₂` is a right derived functor along
`L₂`, then `G ⋙ RF₂` is one along `L₁`. -/
theorem isRightDerivedFunctor_comp_isEquivalence {F₂ : K ⥤ E₂} {RF₂ : D₂ ⥤ E₂}
    (α₂ : F₂ ⟶ L₂ ⋙ RF₂) [RF₂.IsRightDerivedFunctor α₂ W] (hG : L₁ ⋙ G ≅ L₂) :
    (G ⋙ RF₂).IsRightDerivedFunctor (transportRightDerivedUnit α₂ hG) W := by
  rw [Functor.isRightDerivedFunctor_iff_isLeftKanExtension]
  have h₂ : RF₂.IsLeftKanExtension α₂ := by
    rwa [← Functor.isRightDerivedFunctor_iff_isLeftKanExtension _ _ W]
  rw [← Functor.isLeftKanExtension_iff_precomp_equivalence (G := 𝟭 K) (G' := G)
    (transportRightDerivedUnit α₂ hG) α₂ (Functor.leftUnitor L₂ ≪≫ hG.symm)
    (Functor.leftUnitor F₂).symm (Iso.refl (G ⋙ RF₂)) ?_]
  · exact h₂
  · ext X
    simp [transportRightDerivedUnit]

/-- Let `RF₁` and `RF₂` be right derived functors of `F₁` along `L₁` and of `F₂` along `L₂`. If
equivalences `G` and `J` carry `L₁` to `L₂` and `F₁` to `F₂`, then `RF₁ ⋙ J ≅ G ⋙ RF₂`. -/
def rightDerivedModelIso
    {F₁ : K ⥤ E₁} {RF₁ : D₁ ⥤ E₁} (α₁ : F₁ ⟶ L₁ ⋙ RF₁) [RF₁.IsRightDerivedFunctor α₁ W]
    {F₂ : K ⥤ E₂} {RF₂ : D₂ ⥤ E₂} (α₂ : F₂ ⟶ L₂ ⋙ RF₂) [RF₂.IsRightDerivedFunctor α₂ W]
    (hG : L₁ ⋙ G ≅ L₂) (hF : F₁ ⋙ J ≅ F₂) :
    RF₁ ⋙ J ≅ G ⋙ RF₂ :=
  letI := isRightDerivedFunctor_comp_isEquivalence W α₂ hG
  Functor.rightDerivedNatIso (RF₁ ⋙ J) (G ⋙ RF₂)
    (whiskerRight α₁ J ≫ (Functor.associator L₁ RF₁ J).hom)
    (transportRightDerivedUnit α₂ hG) W hF

/-- Let `G` be an equivalence that carries `L₁` to `L₂`, and let `LF₂` be a functor with
`L₂ ⋙ LF₂ ⟶ F₂`. The induced transformation `L₁ ⋙ G ⋙ LF₂ ⟶ F₂`. -/
def transportLeftDerivedCounit {F₂ : K ⥤ E₂} {LF₂ : D₂ ⥤ E₂} (α₂ : L₂ ⋙ LF₂ ⟶ F₂)
    (hG : L₁ ⋙ G ≅ L₂) : L₁ ⋙ (G ⋙ LF₂) ⟶ F₂ :=
  (Functor.associator L₁ G LF₂).inv ≫ whiskerRight hG.hom LF₂ ≫ α₂

/-- Let `G` be an equivalence that carries `L₁` to `L₂`. If `LF₂` is a left derived functor along
`L₂`, then `G ⋙ LF₂` is one along `L₁`. -/
theorem isLeftDerivedFunctor_comp_isEquivalence {F₂ : K ⥤ E₂} {LF₂ : D₂ ⥤ E₂}
    (α₂ : L₂ ⋙ LF₂ ⟶ F₂) [LF₂.IsLeftDerivedFunctor α₂ W] (hG : L₁ ⋙ G ≅ L₂) :
    (G ⋙ LF₂).IsLeftDerivedFunctor (transportLeftDerivedCounit α₂ hG) W := by
  rw [Functor.isLeftDerivedFunctor_iff_isRightKanExtension]
  have h₂ : LF₂.IsRightKanExtension α₂ := by
    rwa [← Functor.isLeftDerivedFunctor_iff_isRightKanExtension _ _ W]
  rw [← Functor.isRightKanExtension_iff_precomp_equivalence (G := 𝟭 K) (G' := G)
    (transportLeftDerivedCounit α₂ hG) α₂ (Functor.leftUnitor L₂ ≪≫ hG.symm)
    (Functor.leftUnitor F₂).symm (Iso.refl (G ⋙ LF₂)) ?_]
  · exact h₂
  · ext X
    simp [transportLeftDerivedCounit]

/-- Let `LF₁` and `LF₂` be left derived functors of `F₁` along `L₁` and of `F₂` along `L₂`. If
equivalences `G` and `J` carry `L₁` to `L₂` and `F₁` to `F₂`, then `LF₁ ⋙ J ≅ G ⋙ LF₂`. -/
def leftDerivedModelIso
    {F₁ : K ⥤ E₁} {LF₁ : D₁ ⥤ E₁} (α₁ : L₁ ⋙ LF₁ ⟶ F₁) [LF₁.IsLeftDerivedFunctor α₁ W]
    {F₂ : K ⥤ E₂} {LF₂ : D₂ ⥤ E₂} (α₂ : L₂ ⋙ LF₂ ⟶ F₂) [LF₂.IsLeftDerivedFunctor α₂ W]
    (hG : L₁ ⋙ G ≅ L₂) (hF : F₁ ⋙ J ≅ F₂) :
    LF₁ ⋙ J ≅ G ⋙ LF₂ :=
  letI := isLeftDerivedFunctor_comp_isEquivalence W α₂ hG
  Functor.leftDerivedNatIso (LF₁ ⋙ J) (G ⋙ LF₂)
    ((Functor.associator L₁ LF₁ J).inv ≫ whiskerRight α₁ J)
    (transportLeftDerivedCounit α₂ hG) W hF

end Derived

/-! ### The localization of the homotopy category -/

section Shrink

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- The equivalence between the standard derived category and that with morphisms in `w` commutes
with the localization functors of the homotopy category. -/
def shrinkComparisonQhIso :
    @DerivedCategory.Qh C _ _
        (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C) ≅
      @DerivedCategory.Qh C _ _ (HasDerivedCategory.standard C) ⋙
        (DCAG.Injectives.grothendieckModelEquiv C).functor :=
  Quotient.natIsoLift (r := homotopic C (ComplexShape.up ℤ))
    (@DerivedCategory.quotientCompQhIso C _ _
        (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C) ≪≫
      eqToIso (DCAG.Injectives.grothendieckModelEquiv_comp_Q C).symm ≪≫
      Functor.isoWhiskerRight
        (@DerivedCategory.quotientCompQhIso C _ _ (HasDerivedCategory.standard C)).symm
        (DCAG.Injectives.grothendieckModelEquiv C).functor ≪≫
      Functor.associator _ _ _)

end Shrink

/-- The equivalence between the standard derived category of `𝒪_X`-modules and that with morphisms
in `Type u`. -/
abbrev schemeModulesComparison (X : Scheme.{u}) :
    @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard X.Modules) ≌
      DerivedCategory X.Modules :=
  DCAG.Injectives.grothendieckModelEquiv X.Modules

/-! ### Derived direct and inverse image -/

section RingedSpaces

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The derived direct image along a morphism of ringed spaces commutes with the equivalences
between the standard derived categories and those with morphisms in `Type u`. -/
def derivedPushforwardModelIso :
    @derivedPushforward X Y f (HasDerivedCategory.standard _) (HasDerivedCategory.standard _) ⋙
        (DCAG.Injectives.grothendieckModelEquiv
          (SheafOfModules.{u} (structureSheafRing Y))).functor ≅
      (DCAG.Injectives.grothendieckModelEquiv
          (SheafOfModules.{u} (structureSheafRing X))).functor ⋙
        @derivedPushforward X Y f
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} _)
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} _) :=
  rightDerivedModelIso
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))
    (@derivedPushforwardUnit X Y f (HasDerivedCategory.standard _)
      (HasDerivedCategory.standard _))
    (@derivedPushforwardUnit X Y f
      (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} _)
      (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} _))
    (shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing X))).symm
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        (shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing Y))).symm)

/-- The derived inverse image along a morphism of ringed spaces commutes with the equivalences
between the standard derived categories and those with morphisms in `Type u`. -/
def derivedPullbackModelIso :
    @derivedPullback X Y f (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)
          inferInstance ⋙
        (DCAG.Injectives.grothendieckModelEquiv
          (SheafOfModules.{u} (structureSheafRing X))).functor ≅
      (DCAG.Injectives.grothendieckModelEquiv
          (SheafOfModules.{u} (structureSheafRing Y))).functor ⋙
        @derivedPullback X Y f
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} _)
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} _) inferInstance :=
  leftDerivedModelIso
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
    (@derivedPullbackComparison X Y f (HasDerivedCategory.standard _)
      (HasDerivedCategory.standard _) inferInstance)
    (@derivedPullbackComparison X Y f
      (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} _)
      (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} _) inferInstance)
    (shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing Y))).symm
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        (shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing X))).symm)

end RingedSpaces

end DCAG.DerivedModel
