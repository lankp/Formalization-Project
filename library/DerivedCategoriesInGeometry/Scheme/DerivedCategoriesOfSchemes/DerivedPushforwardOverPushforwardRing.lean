/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/DerivedPushforwardOverPushforwardRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardAnyModel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.DerivedQCoh.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.ToSheafFiniteColimits
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
public import Preliminaries.SitesAndSheaves.GlobalSections
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals

/-!
# Derived direct image of modules over the direct image of the structure sheaf

Let `f : X ⟶ S` be a morphism of schemes. The direct image of an `𝒪_X`-module is a module over the
sheaf of rings `f_* 𝒪_X`. The total right derived functor `Φ : D(𝒪_X) ⥤ D(f_* 𝒪_X)` of this functor,
followed by restriction of scalars along `𝒪_S ⟶ f_* 𝒪_X`, is `Rf_*`. For an affine morphism `Φ` maps
`D_QCoh(𝒪_X)` to `D_QCoh(f_* 𝒪_X)`.

## Main definitions

* `DCAG.AlgebraicGeometry.DerivedAffinePushforward.derivedPushforwardOverRing` — the functor
  `Φ : D(𝒪_X) ⥤ D(f_* 𝒪_X)`, with comparison map
  `derivedPushforwardOverRingUnit`.
* `DCAG.AlgebraicGeometry.DerivedAffinePushforward.derivedQuasicoherentPushforwardOverRing` —
  the restriction of `Φ` to a functor `D_QCoh(𝒪_X) ⥤ D_QCoh(f_* 𝒪_X)`, for `f` affine.

## Main results

* `derivedPushforwardOverRingCompRestrictScalarsIso` — the factorisation of `Rf_*`: the
  composite of `Φ` with the functor `D(f_* 𝒪_X) ⥤ D(𝒪_S)` induced by restriction of scalars
  is `Rf_*`.
* `isQuasicoherent_homologyFunctor_derivedPushforwardOverRing_of_isAffineHom` — for an affine
  morphism, the cohomology sheaves of `Φ K` are quasi-coherent over `f_* 𝒪_X` whenever those
  of `K` are quasi-coherent over `𝒪_X`.

## References

* [Stacks, Tag 0AVW](https://stacks.math.columbia.edu/tag/0AVW)
* [Stacks, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe v w u


namespace DCAG.AlgebraicGeometry.DerivedAffinePushforward

open DCAG.AlgebraicGeometry.AffineQcohPushforward
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
  (isRightDerivedFunctor_of_isIso_app_isKInjective)

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The direct image of `𝒪_X`-modules over `f_* 𝒪_X` is additive. -/
instance pushforwardModules_additive :
    (pushforwardModules.{u} f.base X.ringCatSheaf).Additive where
  map_add := rfl

/-- Restriction of scalars along `𝒪_S ⟶ f_* 𝒪_X`, from modules over `f_* 𝒪_X` to `𝒪_S`-modules. -/
abbrev scalarRestriction : SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf) ⥤
    SheafOfModules.{u} S.ringCatSheaf :=
  SheafOfModules.restrictScalars f.toRingCatSheafHom

/-- Restriction of scalars along `𝒪_S ⟶ f_* 𝒪_X` is additive. -/
instance scalarRestriction_additive : (scalarRestriction f).Additive where
  map_add := rfl

/-- Restriction of scalars along `𝒪_S ⟶ f_* 𝒪_X` is left exact. -/
instance scalarRestriction_preservesFiniteLimits :
    PreservesFiniteLimits (scalarRestriction f) :=
  DCAG.AlgebraicGeometry.RestrictScalarsColimits.preservesFiniteLimits_restrictScalars.{u} _

/-- Restriction of scalars along `𝒪_S ⟶ f_* 𝒪_X` is right exact. -/
instance scalarRestriction_preservesFiniteColimits :
    PreservesFiniteColimits (scalarRestriction f) :=
  DCAG.AlgebraicGeometry.RestrictScalarsColimits.preservesFiniteColimits_restrictScalars.{u} _

/-- The direct image `f_*` is the direct image over `f_* 𝒪_X` followed by restriction of scalars. -/
abbrev pushforwardModulesCompScalarRestrictionIso :
    pushforwardModules.{u} f.base X.ringCatSheaf ⋙ scalarRestriction f ≅
      AlgebraicGeometry.pushforwardSheafOfModules f :=
  Iso.refl _

section Derived

variable [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf))]

/-- The direct image of complexes over `f_* 𝒪_X`, followed by the localization to the derived
category. -/
abbrev pushforwardOverRingToDerivedCategory :
    HomotopyCategory (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ) ⥤
      DerivedCategory (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf)) :=
  (pushforwardModules.{u} f.base X.ringCatSheaf).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh

/-- The direct image over `f_* 𝒪_X` has a pointwise right derived functor. -/
instance pushforwardOverRing_hasPointwiseRightDerivedFunctor :
    (pushforwardOverRingToDerivedCategory.{w} f).HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
      u, w, w, u + 1, u + 1, u + 1}
      (pushforwardOverRingToDerivedCategory.{w} f)
      (AlgebraicGeometry.exists_quasiIso_isKInjective_ringCatSheaf X)).1

/-- The derived direct image over `f_* 𝒪_X` exists. -/
instance pushforwardOverRing_hasRightDerivedFunctor :
    (pushforwardOverRingToDerivedCategory.{w} f).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)) :=
  Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _

/-- The functor `Φ : D(𝒪_X) ⥤ D(f_* 𝒪_X)` of [Stacks, Tag 0AVW]: the total right derived functor of
direct image over `f_* 𝒪_X`. -/
abbrev derivedPushforwardOverRing :
    DerivedCategory (SheafOfModules.{u} X.ringCatSheaf) ⥤
      DerivedCategory (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf)) :=
  (pushforwardOverRingToDerivedCategory.{w} f).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))

/-- The canonical comparison from degreewise direct image over `f_* 𝒪_X` to `Φ`. -/
abbrev derivedPushforwardOverRingUnit :
    pushforwardOverRingToDerivedCategory.{w} f ⟶
      DerivedCategory.Qh ⋙ derivedPushforwardOverRing.{w} f :=
  (pushforwardOverRingToDerivedCategory.{w} f).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))

/-- For a K-injective complex `I` the canonical morphism `f_* I ⟶ Φ I` is an isomorphism. -/
theorem isIso_derivedPushforwardOverRingUnit_app_of_isKInjective
    (I : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ) (hI : I.IsKInjective) :
    IsIso ((derivedPushforwardOverRingUnit.{w} f).app
      ((HomotopyCategory.quotient (SheafOfModules.{u} X.ringCatSheaf)
        (ComplexShape.up ℤ)).obj I)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
      u, w, w, u + 1, u + 1, u + 1}
      (pushforwardOverRingToDerivedCategory.{w} f)
      (AlgebraicGeometry.exists_quasiIso_isKInjective_ringCatSheaf X)).2
    DerivedCategory.Qh (derivedPushforwardOverRing.{w} f)
    (derivedPushforwardOverRingUnit.{w} f) I hI

end Derived

/-! ### The factorisation of the derived direct image -/

section Factorisation

variable [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} S.ringCatSheaf)]

/-- The direct image of complexes, localized to `D(𝒪_S)`, is the direct image over `f_* 𝒪_X`
followed by the functor on derived categories that restriction of scalars induces. -/
abbrev derivedFactorisationComparison :
    AlgebraicGeometry.AnyModel.pushforwardToDerivedCategory.{w} f ≅
      pushforwardOverRingToDerivedCategory.{w} f ⋙ (scalarRestriction f).mapDerivedCategory :=
  Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso (pushforwardModulesCompScalarRestrictionIso f)
        (ComplexShape.up ℤ)).symm DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (scalarRestriction f).mapDerivedCategoryFactorsh.symm ≪≫
    (Functor.associator _ _ _).symm

/-- The natural transformation from the direct image of complexes, localized to `D(𝒪_S)`, to `Φ`
followed by the derived restriction of scalars. -/
abbrev derivedFactorisationUnit :
    AlgebraicGeometry.AnyModel.pushforwardToDerivedCategory.{w} f ⟶
      DerivedCategory.Qh ⋙
        (derivedPushforwardOverRing.{w} f ⋙ (scalarRestriction f).mapDerivedCategory) :=
  (derivedFactorisationComparison.{w} f).hom ≫
    Functor.whiskerRight (derivedPushforwardOverRingUnit.{w} f)
      (scalarRestriction f).mapDerivedCategory ≫
    (Functor.associator _ _ _).hom

/-- `Φ` followed by the functor `D(f_* 𝒪_X) ⥤ D(𝒪_S)` induced by restriction of scalars is a
right derived functor of the direct image of complexes. -/
theorem isRightDerivedFunctor_derivedPushforwardOverRing_comp :
    (derivedPushforwardOverRing.{w} f ⋙ (scalarRestriction f).mapDerivedCategory
      ).IsRightDerivedFunctor (derivedFactorisationUnit.{w} f)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)) := by
  refine isRightDerivedFunctor_of_isIso_app_isKInjective.{u, w, w, u + 1, u + 1, u + 1}
    (AlgebraicGeometry.AnyModel.pushforwardToDerivedCategory.{w} f)
    (AlgebraicGeometry.exists_quasiIso_isKInjective_ringCatSheaf X)
    DerivedCategory.Qh _ _ (fun I hI ↦ ?_)
  have := isIso_derivedPushforwardOverRingUnit_app_of_isKInjective.{w} f I hI
  simp only [derivedFactorisationUnit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.comp_id]
  infer_instance

/-- The derived direct image `Rf_*` is `Φ` followed by the functor `D(f_* 𝒪_X) ⥤ D(𝒪_S)` that
restriction of scalars along `𝒪_S ⟶ f_* 𝒪_X` induces. This is the second statement of
[Stacks, Tag 0AVW], for an arbitrary morphism of schemes. -/
@[stacks 0AVW "the factorisation of Rf_* through D(f_*𝒪_X)"]
def derivedPushforwardOverRingCompRestrictScalarsIso :
    AlgebraicGeometry.AnyModel.derivedPushforward.{w} f ≅
      derivedPushforwardOverRing.{w} f ⋙ (scalarRestriction f).mapDerivedCategory :=
  have := isRightDerivedFunctor_derivedPushforwardOverRing_comp.{w} f
  Functor.rightDerivedNatIso _ _ (AlgebraicGeometry.AnyModel.derivedPushforwardUnit.{w} f)
    (derivedFactorisationUnit.{w} f)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))
    (Iso.refl _)

/-! ### Quasi-coherence -/

/-- Let `f` be affine and let `E` have quasi-coherent cohomology sheaves. Then the cohomology
sheaves of `Φ E` are quasi-coherent modules over `f_* 𝒪_X`. -/
theorem isQuasicoherent_homologyFunctor_derivedPushforwardOverRing_of_isAffineHom
    [IsAffineHom f] (E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} X.ringCatSheaf) i).obj E).IsQuasicoherent) (i : ℤ) :
    ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf)) i).obj
        ((derivedPushforwardOverRing.{w} f).obj E)).IsQuasicoherent := by
  rw [← DCAG.AlgebraicGeometry.QcohLimits.affine_isQuasicoherent_restrictScalars_iff f]
  refine (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor (SheafOfModules.{u} S.ringCatSheaf) i).mapIso
        ((derivedPushforwardOverRingCompRestrictScalarsIso.{w} f).app E) ≪≫
      ((scalarRestriction f).mapDerivedCategoryCompHomologyFunctorIso i).app
        ((derivedPushforwardOverRing.{w} f).obj E))
    (AlgebraicGeometry.AnyModel.isQuasicoherent_homologyFunctor_derivedPushforward_of_isAffineHom
      f E hcoh i)

/-- The restriction `D_QCoh(𝒪_X) ⥤ D_QCoh(f_* 𝒪_X)` of `Φ`, for `f` affine. -/
def derivedQuasicoherentPushforwardOverRing [IsAffineHom f] :
    (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherent X.ringCatSheaf)).FullSubcategory ⥤
      (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent
        (pushforwardRing f.base X.ringCatSheaf))).FullSubcategory :=
  ObjectProperty.lift _
    (ObjectProperty.ι (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherent X.ringCatSheaf)) ⋙
      derivedPushforwardOverRing.{w} f)
    (fun E i ↦ isQuasicoherent_homologyFunctor_derivedPushforwardOverRing_of_isAffineHom.{w}
      f E.obj E.property i)

end Factorisation

end DCAG.AlgebraicGeometry.DerivedAffinePushforward
