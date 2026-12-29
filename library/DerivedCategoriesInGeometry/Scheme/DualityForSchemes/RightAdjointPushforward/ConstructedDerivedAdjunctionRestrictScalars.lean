/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/ConstructedDerivedAdjunctionRestrictScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.ConstructedDerivedAdjunction
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.DerivedInternalHom
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.DerivedRestrictionSheafHomAdjunction
public import Preliminaries.Tags.StacksAttribute

/-!
# The derived adjunction between restriction of scalars and `R ℰom(f₊ 𝒪_Y, -)`

For a morphism of schemes `f : Y ⟶ X`, the functor `D(f₊ 𝒪_Y) ⥤ D(𝒪_X)` induced by restriction
of scalars is left adjoint to `R ℰom(f₊ 𝒪_Y, -) : D(𝒪_X) ⥤ D(f₊ 𝒪_Y)`, and the counit of this
adjunction is induced by evaluation at `1`.

## Main definitions

* `AlgebraicGeometry.derivedRestrictScalarsHomAdjunction`: The adjunction
  `derivedRestrictionOfScalars f ⊣ derivedHomSheaf f`.

## Main results

* `AlgebraicGeometry.restrictScalars_mapDerivedCategory_isLeftDerivedFunctor`: Restriction of
  scalars on derived categories is the left derived functor of restriction of scalars.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Functor

attribute [local instance] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The functor induced by restriction of scalars on derived categories is the left derived
functor of restriction of scalars, which is exact. -/
public theorem restrictScalars_mapDerivedCategory_isLeftDerivedFunctor :
    letI := restrictScalars_additive f
    letI := restrictionPreservesFiniteLimits f.toRingCatSheafHom
    letI := restrictScalars_preservesFiniteColimits f
    (SheafOfModules.restrictScalars f.toRingCatSheafHom).mapDerivedCategory.IsLeftDerivedFunctor
      (SheafOfModules.restrictScalars f.toRingCatSheafHom).mapDerivedCategoryFactorsh.hom
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (pushforwardRingCatSheaf f)) (ComplexShape.up ℤ)) := by
  let := restrictScalars_additive f
  let := restrictionPreservesFiniteLimits f.toRingCatSheafHom
  let := restrictScalars_preservesFiniteColimits f
  have hR : (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (pushforwardRingCatSheaf f)) (ComplexShape.up ℤ)).IsInvertedBy
      ((SheafOfModules.restrictScalars f.toRingCatSheafHom).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) := by
    rw [MorphismProperty.IsInvertedBy.iff_of_iso _
      (SheafOfModules.restrictScalars f.toRingCatSheafHom).mapDerivedCategoryFactorsh.symm]
    exact MorphismProperty.IsInvertedBy.of_comp _ DerivedCategory.Qh
      (Localization.inverts _ _) _
  apply (Functor.isLeftDerivedFunctor_iff_of_inverts _ _ hR).2
  infer_instance

/-- The adjunction of Stacks 0BV0: for a morphism of schemes `f : Y ⟶ X`, the functor
`R ℰom(f₊ 𝒪_Y, -) : D(𝒪_X) ⥤ D(f₊ 𝒪_Y)` is right adjoint to the functor `D(f₊ 𝒪_Y) ⥤ D(𝒪_X)`
induced by restriction of scalars, by the adjunction derived from
`RingedSpaceModuleAdjunction.restrictScalarsHomAdjunction` termwise. -/
public noncomputable def derivedRestrictScalarsHomAdjunction :
    derivedRestrictionOfScalars f ⊣ derivedHomSheaf f :=
  letI := restrictScalars_additive f
  letI := homSheaf_additive f
  letI := restrictionPreservesFiniteLimits f.toRingCatSheafHom
  letI := restrictScalars_preservesFiniteColimits f
  letI := restrictScalars_mapDerivedCategory_isLeftDerivedFunctor f
  derivedRestrictionSheafHomAdjunction f
    (RingedSpaceModuleAdjunction.homSheaf f.toRingCatSheafHom)
    (RingedSpaceModuleAdjunction.restrictScalarsHomAdjunction f.toRingCatSheafHom)
    (derivedHomSheaf f) (derivedHomSheafUnit f)
    (SheafOfModules.restrictScalars f.toRingCatSheafHom).mapDerivedCategory
    (SheafOfModules.restrictScalars f.toRingCatSheafHom).mapDerivedCategoryFactorsh.hom

end AlgebraicGeometry
