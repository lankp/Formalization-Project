/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/ConstructedDerivedAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.DerivedAdjunction
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.SheavesOfModules.Sheaves.Functors.Module.HomSheaf

/-!
# The derived functors of `ℰom(f₊ 𝒪_Y, -)`

Let `f : Y ⟶ X` be a morphism of schemes.  The functor `ℰom(f₊ 𝒪_Y, -)` from `𝒪_X`-modules to
`f₊ 𝒪_Y`-modules of [Stacks, Tag 0BUZ] is right adjoint to restriction of scalars, which is exact.
This file has their derived functors.  The functor `R ℰom(f₊ 𝒪_Y, -)` is right adjoint to
restriction of scalars `D(f₊ 𝒪_Y) ⥤ D(𝒪_X)`, and followed by it is the derived functor of
`ℰom(f₊ 𝒪_Y, -)` with values in `𝒪_X`-modules.

## Main definitions

* `AlgebraicGeometry.derivedRestrictionOfScalars`: restriction of scalars `D(f₊ 𝒪_Y) ⥤ D(𝒪_X)`.
* `AlgebraicGeometry.derivedHomSheaf`: the functor `R ℰom(f₊ 𝒪_Y, -) : D(𝒪_X) ⥤ D(f₊ 𝒪_Y)`.
* `AlgebraicGeometry.derivedInternalHomPushforward`: the functor
  `R ℰom_{𝒪_X}(f₊ 𝒪_Y, -) : D(𝒪_X) ⥤ D(𝒪_X)`.

## Main results

* `AlgebraicGeometry.derivedRestriction_adj_derivedHomSheaf`: `R ℰom(f₊ 𝒪_Y, -)` is right adjoint to
  restriction of scalars.
* `AlgebraicGeometry.derivedHomSheaf_comp_derivedRestriction_iso`: `R ℰom(f₊ 𝒪_Y, -)` followed by
  restriction of scalars is `R ℰom_{𝒪_X}(f₊ 𝒪_Y, -)`.

## Implementation notes

The derived categories are the models `HasDerivedCategory.standard`.  The categories of sheaves of
modules reach their preadditive structure on several paths, so the additivity and exactness of the
functors are given by name.

## References

* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [Stacks Project, Tag 0BUZ](https://stacks.math.columbia.edu/tag/0BUZ)
* [Stacks Project, Tag 0BV0](https://stacks.math.columbia.edu/tag/0BV0)
* [Stacks Project, Tag 0BV1](https://stacks.math.columbia.edu/tag/0BV1)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Functor

attribute [local instance] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

/-- Every complex of modules on a scheme has a quasi-isomorphism into a K-injective complex.  See
also [Stacks, Tag 079P]. -/
theorem exists_isKInjective_quasiIso (Z : Scheme.{u})
    (K : CochainComplex (SheafOfModules.{u} Z.ringCatSheaf) ℤ) :
    ∃ (I : CochainComplex (SheafOfModules.{u} Z.ringCatSheaf) ℤ) (q : K ⟶ I),
      I.IsKInjective ∧ QuasiIso q :=
  DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _ K

/-- Every functor on the homotopy category of complexes of modules on a scheme has a pointwise right
derived functor. -/
instance hasPointwiseRightDerivedFunctor_schemeModules {Z : Scheme.{u}}
    {H : Type (u + 1)} [Category.{u + 1} H]
    (F : HomotopyCategory (SheafOfModules.{u} Z.ringCatSheaf) (ComplexShape.up ℤ) ⥤ H) :
    F.HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} Z.ringCatSheaf) (ComplexShape.up ℤ)) :=
  DCAG.DerivedFunctor.hasPointwiseRightDerivedFunctor_of_exists_isKInjective F
    (exists_isKInjective_quasiIso Z)

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- Restriction of scalars from `f₊ 𝒪_Y`-modules to `𝒪_X`-modules is additive. -/
theorem restrictScalars_additive :
    (SheafOfModules.restrictScalars.{u} f.toRingCatSheafHom).Additive :=
  SheafOfModules.instAdditiveRestrictScalars f.toRingCatSheafHom

/-- The functor `ℰom(f₊ 𝒪_Y, -)` from `𝒪_X`-modules to `f₊ 𝒪_Y`-modules [Stacks, Tag 0BUZ] is
additive. -/
theorem homSheaf_additive :
    (RingedSpaceModuleAdjunction.homSheaf.{u} f.toRingCatSheafHom).Additive :=
  have := restrictScalars_additive f
  (RingedSpaceModuleAdjunction.restrictScalarsHomAdjunction
    f.toRingCatSheafHom).right_adjoint_additive

/-- The functor `ℰom(f₊ 𝒪_Y, -)` with values in `𝒪_X`-modules is additive. -/
theorem homSheaf_comp_restrictScalars_additive :
    (RingedSpaceModuleAdjunction.homSheaf.{u} f.toRingCatSheafHom ⋙
      SheafOfModules.restrictScalars.{u} f.toRingCatSheafHom).Additive :=
  have := restrictScalars_additive f
  have := homSheaf_additive f
  inferInstance

/-- Restriction of scalars from `f₊ 𝒪_Y`-modules to `𝒪_X`-modules preserves finite colimits. -/
theorem restrictScalars_preservesFiniteColimits :
    Limits.PreservesFiniteColimits (SheafOfModules.restrictScalars.{u} f.toRingCatSheafHom) :=
  have : (SheafOfModules.restrictScalars.{u} f.toRingCatSheafHom).IsLeftAdjoint :=
    (RingedSpaceModuleAdjunction.restrictScalarsHomAdjunction
      f.toRingCatSheafHom).isLeftAdjoint
  inferInstance

/-- **Restriction of scalars `D(f₊ 𝒪_Y) ⥤ D(𝒪_X)`** on derived categories. -/
noncomputable def derivedRestrictionOfScalars :
    DerivedCategory (SheafOfModules.{u} (pushforwardRingCatSheaf f)) ⥤
      DerivedCategory (SheafOfModules.{u} X.ringCatSheaf) :=
  letI := restrictScalars_additive f
  letI := restrictionPreservesFiniteLimits f.toRingCatSheafHom
  letI := restrictScalars_preservesFiniteColimits f
  (SheafOfModules.restrictScalars f.toRingCatSheafHom).mapDerivedCategory

/-- **The functor `R ℰom(f₊ 𝒪_Y, -) : D(𝒪_X) ⥤ D(f₊ 𝒪_Y)`**, the right derived functor of
`ℰom(f₊ 𝒪_Y, -)`. -/
noncomputable def derivedHomSheaf :
    DerivedCategory (SheafOfModules.{u} X.ringCatSheaf) ⥤
      DerivedCategory (SheafOfModules.{u} (pushforwardRingCatSheaf f)) :=
  letI := homSheaf_additive f
  ((RingedSpaceModuleAdjunction.homSheaf f.toRingCatSheafHom).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))

/-- The natural transformation from `ℰom(f₊ 𝒪_Y, -)` to its right derived functor. -/
noncomputable def derivedHomSheafUnit :
    letI := homSheaf_additive f
    (RingedSpaceModuleAdjunction.homSheaf f.toRingCatSheafHom).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ derivedHomSheaf f :=
  letI := homSheaf_additive f
  ((RingedSpaceModuleAdjunction.homSheaf f.toRingCatSheafHom).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))

/-- The functor `R ℰom(f₊ 𝒪_Y, -)` is the right derived functor of `ℰom(f₊ 𝒪_Y, -)`. -/
instance derivedHomSheaf_isRightDerivedFunctor :
    (derivedHomSheaf f).IsRightDerivedFunctor (derivedHomSheafUnit f)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)) := by
  let := homSheaf_additive f
  unfold derivedHomSheaf derivedHomSheafUnit
  infer_instance

/-- **The functor `R ℰom(f₊ 𝒪_Y, -) : D(𝒪_X) ⥤ D(f₊ 𝒪_Y)` is right adjoint to restriction of
scalars** [Stacks, Tag 0BV0]. -/
@[stacks 0BV0]
theorem derivedRestriction_adj_derivedHomSheaf :
    Nonempty (derivedRestrictionOfScalars f ⊣ derivedHomSheaf f) := by
  let := restrictScalars_additive f
  let := homSheaf_additive f
  let := restrictionPreservesFiniteLimits f.toRingCatSheafHom
  let := restrictScalars_preservesFiniteColimits f
  exact ⟨DCAG.DerivedFunctor.derivedAdjunction
    (RingedSpaceModuleAdjunction.restrictScalarsHomAdjunction f.toRingCatSheafHom)
    (derivedHomSheaf f) (derivedHomSheafUnit f) (exists_isKInjective_quasiIso X)⟩

/-- **The functor `R ℰom_{𝒪_X}(f₊ 𝒪_Y, -) : D(𝒪_X) ⥤ D(𝒪_X)`**, the right derived functor of
`ℰom(f₊ 𝒪_Y, -)` with values in `𝒪_X`-modules. -/
noncomputable def derivedInternalHomPushforward :
    DerivedCategory (SheafOfModules.{u} X.ringCatSheaf) ⥤
      DerivedCategory (SheafOfModules.{u} X.ringCatSheaf) :=
  letI := homSheaf_comp_restrictScalars_additive f
  ((RingedSpaceModuleAdjunction.homSheaf f.toRingCatSheafHom ⋙
          SheafOfModules.restrictScalars f.toRingCatSheafHom).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))

/-- The natural transformation from `ℰom(f₊ 𝒪_Y, -)`, with values in `𝒪_X`-modules, to its right
derived functor. -/
noncomputable def derivedInternalHomPushforwardUnit :
    letI := homSheaf_comp_restrictScalars_additive f
    (RingedSpaceModuleAdjunction.homSheaf f.toRingCatSheafHom ⋙
          SheafOfModules.restrictScalars f.toRingCatSheafHom).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ derivedInternalHomPushforward f :=
  letI := homSheaf_comp_restrictScalars_additive f
  ((RingedSpaceModuleAdjunction.homSheaf f.toRingCatSheafHom ⋙
          SheafOfModules.restrictScalars f.toRingCatSheafHom).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))

/-- The functor `R ℰom_{𝒪_X}(f₊ 𝒪_Y, -)` is the right derived functor of `ℰom(f₊ 𝒪_Y, -)` with
values in `𝒪_X`-modules. -/
instance derivedInternalHomPushforward_isRightDerivedFunctor :
    (derivedInternalHomPushforward f).IsRightDerivedFunctor
      (derivedInternalHomPushforwardUnit f)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)) := by
  let := homSheaf_comp_restrictScalars_additive f
  unfold derivedInternalHomPushforward derivedInternalHomPushforwardUnit
  infer_instance

/-- On homotopy categories, `ℰom(f₊ 𝒪_Y, -)` with values in `𝒪_X`-modules, followed by the
localization, is `ℰom(f₊ 𝒪_Y, -)` followed by the localization and restriction of scalars
`D(f₊ 𝒪_Y) ⥤ D(𝒪_X)`. -/
noncomputable def homSheafCompRestrictScalarsHomotopyIso :
    letI := homSheaf_additive f
    letI := homSheaf_comp_restrictScalars_additive f
    (RingedSpaceModuleAdjunction.homSheaf f.toRingCatSheafHom ⋙
          SheafOfModules.restrictScalars f.toRingCatSheafHom).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ≅
      ((RingedSpaceModuleAdjunction.homSheaf f.toRingCatSheafHom).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⋙ derivedRestrictionOfScalars f :=
  letI := restrictScalars_additive f
  letI := homSheaf_additive f
  letI := homSheaf_comp_restrictScalars_additive f
  letI := restrictionPreservesFiniteLimits f.toRingCatSheafHom
  letI := restrictScalars_preservesFiniteColimits f
  isoWhiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl _) (ComplexShape.up ℤ)).symm
      DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft ((RingedSpaceModuleAdjunction.homSheaf f.toRingCatSheafHom).mapHomotopyCategory
        (ComplexShape.up ℤ))
      (SheafOfModules.restrictScalars f.toRingCatSheafHom).mapDerivedCategoryFactorsh.symm ≪≫
    (Functor.associator _ _ _).symm

/-- The natural transformation from `ℰom(f₊ 𝒪_Y, -)`, with values in `𝒪_X`-modules, to
`R ℰom(f₊ 𝒪_Y, -)` followed by restriction of scalars. -/
noncomputable def compositeDerivedHomSheafUnit :
    letI := homSheaf_comp_restrictScalars_additive f
    (RingedSpaceModuleAdjunction.homSheaf f.toRingCatSheafHom ⋙
          SheafOfModules.restrictScalars f.toRingCatSheafHom).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ (derivedHomSheaf f ⋙ derivedRestrictionOfScalars f) :=
  (homSheafCompRestrictScalarsHomotopyIso f).hom ≫
    whiskerRight (derivedHomSheafUnit f) (derivedRestrictionOfScalars f) ≫
    (Functor.associator _ _ _).hom

/-- The functor `R ℰom(f₊ 𝒪_Y, -)` followed by restriction of scalars is the right derived functor
of `ℰom(f₊ 𝒪_Y, -)` with values in `𝒪_X`-modules. -/
instance isRightDerivedFunctor_derivedHomSheaf_comp_derivedRestrictionOfScalars :
    (derivedHomSheaf f ⋙ derivedRestrictionOfScalars f).IsRightDerivedFunctor
      (compositeDerivedHomSheafUnit f)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)) := by
  let := restrictScalars_additive f
  let := homSheaf_additive f
  let := homSheaf_comp_restrictScalars_additive f
  let := restrictionPreservesFiniteLimits f.toRingCatSheafHom
  let := restrictScalars_preservesFiniteColimits f
  rw [Functor.isRightDerivedFunctor_iff_isLeftKanExtension]
  refine (Functor.isLeftKanExtension_iff_of_iso₂ (α₁ := compositeDerivedHomSheafUnit f)
    (α₂ := whiskerRight (derivedHomSheafUnit f) (derivedRestrictionOfScalars f) ≫
      (Functor.associator _ _ _).hom)
    (e := homSheafCompRestrictScalarsHomotopyIso f) (e' := Iso.refl _) ?_).2 ?_
  · simp [compositeDerivedHomSheafUnit]
  · exact (DCAG.DerivedFunctor.isRightDerivedFunctor_comp_mapDerivedCategory _
      (derivedHomSheaf f) (derivedHomSheafUnit f) (SheafOfModules.restrictScalars
        f.toRingCatSheafHom)
      (exists_isKInjective_quasiIso X)).isLeftKanExtension

/-- **The functor `R ℰom(f₊ 𝒪_Y, -)` followed by restriction of scalars is
`R ℰom_{𝒪_X}(f₊ 𝒪_Y, -)`** [Stacks, Tag 0BV1], by a unique isomorphism compatible with the natural
transformations from the underived functor. -/
@[stacks 0BV1]
theorem derivedHomSheaf_comp_derivedRestriction_iso :
    ∃! e : derivedHomSheaf f ⋙ derivedRestrictionOfScalars f ≅
        derivedInternalHomPushforward f,
      compositeDerivedHomSheafUnit f ≫ whiskerLeft DerivedCategory.Qh e.hom =
        derivedInternalHomPushforwardUnit f := by
  let e := Functor.rightDerivedUnique (derivedHomSheaf f ⋙ derivedRestrictionOfScalars f)
    (derivedInternalHomPushforward f) (compositeDerivedHomSheafUnit f)
    (derivedInternalHomPushforwardUnit f)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))
  have he : compositeDerivedHomSheafUnit f ≫ whiskerLeft DerivedCategory.Qh e.hom =
      derivedInternalHomPushforwardUnit f := by
    simp [e, Functor.rightDerivedUnique]
  exact ⟨e, he, fun e' he' ↦ Iso.ext <| Functor.rightDerived_ext
    (RF := derivedHomSheaf f ⋙ derivedRestrictionOfScalars f)
    (α := compositeDerivedHomSheafUnit f)
    (W := HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))
    (derivedInternalHomPushforward f) e'.hom e.hom (he'.trans he.symm)⟩

end AlgebraicGeometry
