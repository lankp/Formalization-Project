/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/NoetherianExtension/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Cohomology.InjectiveQcoh.SectionExtension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherent.WeakSerre.DerivedComparison
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasquePushforwardVanishing
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.Injectives.Spaltenstein.RightDerivedFunctor
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientSystem
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals
public import SchemeTheory.Divisors.TorsionQuasicoherent.Basic
public import SchemeTheory.LocalCohomology.LowDegree
public import SchemeTheory.LocalCohomology.UniformCohomologyBound
public import SchemeTheory.PropertiesOfSchemes.IdealPowerAnnihilator
public import SchemeTheory.PropertiesOfSchemes.LocalCohomology.CanonicalSectionsMap

/-!
# The right derived functor of direct image on quasi-coherent modules

Let `f : X ⟶ Y` be a morphism of Noetherian schemes.  Since `QCoh(𝒪_X)` is a Grothendieck abelian
category, the direct image `f_* : QCoh(𝒪_X) ⥤ QCoh(𝒪_Y)` has a total right derived functor `Φ :
D(QCoh(𝒪_X)) ⥤ D(QCoh(𝒪_Y))`.  It is compatible with `Rf_*` under the comparison functors `D(QCoh) ⥤
D_QCoh` ([Stacks, Tag 09T3]).  Both composites of the square are right derived functors of
`K(QCoh(𝒪_X)) ⥤ D(𝒪_Y)`, because injective quasi-coherent modules on a Noetherian scheme are
flasque, hence acyclic for `f_*`.  The derived categories are the standard models.

## Main definitions

* `AlgebraicGeometry.noetherianPushforwardExtension`: the functor `Φ`.
* `AlgebraicGeometry.noetherianPushforwardExtensionUnit`: its unit.
* `AlgebraicGeometry.noetherianPushforwardExtensionComparison`: the commuting square, after the
  inclusion `D_QCoh(𝒪_Y) ⥤ D(𝒪_Y)`.

## Main results

* `AlgebraicGeometry.noetherianPushforwardExtension_isRightDerivedFunctor`: `Φ` is a total right
  derived functor of direct image on quasi-coherent modules.
* `AlgebraicGeometry.rightAcyclic_pushforward_of_isFlasque`: a flasque sheaf of modules is right
  acyclic for direct image.
* `AlgebraicGeometry.rightAcyclic_pushforward_of_injective_quasicoherent`: an injective
  quasi-coherent module on a Noetherian scheme is right acyclic for direct image.

## References

* [Stacks Project, Tag 09T3](https://stacks.math.columbia.edu/tag/09T3)
* [Stacks Project, Tag 09T2](https://stacks.math.columbia.edu/tag/09T2)
* [Stacks Project, Tag 09T0](https://stacks.math.columbia.edu/tag/09T0)
* [Stacks Project, Tag 0G9N](https://stacks.math.columbia.edu/tag/0G9N)
* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.QuasicoherentDerived (derivedQuasicoherentComparison
  derivedQuasicoherentComparisonCompι)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-- Every complex of quasi-coherent modules on a scheme admits a quasi-isomorphism to a
K-injective complex of quasi-coherent modules. -/
theorem exists_quasiIso_isKInjective_quasicoherentModules (X : Scheme.{u})
    (K : CochainComplex (Scheme.QuasicoherentModules X) ℤ) :
    ∃ (I : CochainComplex (Scheme.QuasicoherentModules X) ℤ) (q : K ⟶ I),
      I.IsKInjective ∧ QuasiIso q :=
  ⟨(DCAG.Injectives.kInjectiveResolutionFunctor _).obj K,
    (DCAG.Injectives.kInjectiveResolutionInclusion _).app K, inferInstance, inferInstance⟩

/-- Termwise pushforward of complexes of quasi-coherent modules, followed by the localization
to the derived category of the target. -/
abbrev quasicoherentPushforwardToDerivedCategory {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    HomotopyCategory (Scheme.QuasicoherentModules X) (ComplexShape.up ℤ) ⥤
      DerivedCategory (Scheme.QuasicoherentModules Y) :=
  (quasicoherentPushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- Termwise direct image of quasi-coherent modules has a pointwise right derived functor. -/
instance quasicoherentPushforwardToDerivedCategory_hasPointwiseRightDerivedFunctor
    {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] :
    (quasicoherentPushforwardToDerivedCategory f).HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso (Scheme.QuasicoherentModules X) (ComplexShape.up ℤ)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
      u, u + 1, u + 1, u + 1, u + 1, u + 1}
    (quasicoherentPushforwardToDerivedCategory f)
    (exists_quasiIso_isKInjective_quasicoherentModules X)).1

/-- **The right derived functor `Φ : D(QCoh(𝒪_X)) ⥤ D(QCoh(𝒪_Y))`** of direct image on
quasi-coherent modules, for a morphism of Noetherian schemes ([Stacks, Tag 09T3]). -/
@[stacks 09T3]
def noetherianPushforwardExtension {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsNoetherian X] [IsNoetherian Y] :
    DerivedCategory (Scheme.QuasicoherentModules X) ⥤
      DerivedCategory (Scheme.QuasicoherentModules Y) :=
  (quasicoherentPushforwardToDerivedCategory f).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (Scheme.QuasicoherentModules X) (ComplexShape.up ℤ))

/-- The unit of `noetherianPushforwardExtension`: the natural transformation from termwise direct
image to `Φ`. -/
def noetherianPushforwardExtensionUnit {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsNoetherian X] [IsNoetherian Y] :
    quasicoherentPushforwardToDerivedCategory f ⟶
      DerivedCategory.Qh ⋙ noetherianPushforwardExtension f :=
  (quasicoherentPushforwardToDerivedCategory f).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (Scheme.QuasicoherentModules X) (ComplexShape.up ℤ))

/-- **`Φ` is a total right derived functor of direct image on quasi-coherent modules.** -/
@[stacks 09T3]
instance noetherianPushforwardExtension_isRightDerivedFunctor {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsNoetherian X] [IsNoetherian Y] :
    (noetherianPushforwardExtension f).IsRightDerivedFunctor
      (noetherianPushforwardExtensionUnit f)
      (HomotopyCategory.quasiIso (Scheme.QuasicoherentModules X) (ComplexShape.up ℤ)) :=
  inferInstanceAs (Functor.IsRightDerivedFunctor
    ((quasicoherentPushforwardToDerivedCategory f).totalRightDerived DerivedCategory.Qh _)
    ((quasicoherentPushforwardToDerivedCategory f).totalRightDerivedUnit
      DerivedCategory.Qh _) _)

/-- **A flasque sheaf of modules on a scheme is right acyclic for direct image.**  See also
[Stacks, Tag 09T0]. -/
theorem rightAcyclic_pushforward_of_isFlasque {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules)
    [TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)] :
    (Scheme.Modules.pushforward f).rightAcyclic M := by
  have hfin : PreservesFiniteLimits (Scheme.Modules.pushforward f) := inferInstance
  refine (((Scheme.Modules.pushforward f).rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus
    M).2 hfin).mpr fun i hi ↦ ?_
  let : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf
      (structureSheafRing X.toLocallyRingedSpace.toRingedSpace)).obj M) :=
    inferInstanceAs (TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj M))
  change IsZero (((RingedSpaceModuleAdjunction.modulePushforward
    (X := X.toLocallyRingedSpace.toRingedSpace) (Y := Y.toLocallyRingedSpace.toRingedSpace)
      f.toLRSHom.toShHom).rightDerivedPlus i).obj M)
  exact DCAG.Cohomology.FlasquePushforward.isZero_rightDerivedPlus_modulePushforward_of_isFlasque
    f.toLRSHom.toShHom M i hi

/-- **An injective quasi-coherent module on a Noetherian scheme is right acyclic for direct image.**
Such a module is flasque by [Stacks, Tag 09T2]. -/
theorem rightAcyclic_pushforward_of_injective_quasicoherent {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsNoetherian X] (J : Scheme.QuasicoherentModules X) [Injective J] :
    (Scheme.Modules.pushforward f).rightAcyclic J.obj :=
  have := isFlasque_of_injective_quasicoherent X J
  rightAcyclic_pushforward_of_isFlasque f J.obj

/-- A natural transformation of functors on the homotopy category of complexes of quasi-coherent
modules is invertible at every K-injective complex if it is so at the complexes with injective
terms. -/
private theorem isIso_app_quotient_of_isKInjective_of_termwise_injective {X : Scheme.{u}}
    {H : Type*} [Category* H]
    {F₁ F₂ : HomotopyCategory (Scheme.QuasicoherentModules X) (ComplexShape.up ℤ) ⥤ H}
    (τ : F₁ ⟶ F₂)
    (hτ : ∀ K : CochainComplex (Scheme.QuasicoherentModules X) ℤ, (∀ n, Injective (K.X n)) →
      IsIso (τ.app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)))
    (I : CochainComplex (Scheme.QuasicoherentModules X) ℤ) (hI : I.IsKInjective) :
    IsIso (τ.app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) := by
  have : ((𝟭 (CochainComplex (Scheme.QuasicoherentModules X) ℤ)).obj I).IsKInjective := hI
  let ι := (DCAG.Injectives.kInjectiveResolutionInclusion _).app I
  have : IsIso ((HomotopyCategory.quotient (Scheme.QuasicoherentModules X)
      (ComplexShape.up ℤ)).map ι) :=
    HomotopyCategory.quotient_inverts_homotopyEquivalences _ _ _
      ((CochainComplex.IsKInjective.quasiIso_iff ι).1 inferInstance)
  exact (τ.isIso_app_iff_of_iso (asIso ((HomotopyCategory.quotient _ _).map ι))).2
    (hτ _ fun _ ↦ inferInstance)

section Comparison

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsNoetherian X] [IsNoetherian Y]
  (RF : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules)
  (α : (Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))]

omit [IsNoetherian Y] in
/-- The unit of a right derived direct image is invertible at a complex of injective quasi-coherent
modules.  See also [Stacks, Tag 0G9N]. -/
private theorem isIso_rightDerivedUnit_app_of_termwise_injective_quasicoherent
    (K : CochainComplex (Scheme.QuasicoherentModules X) ℤ) (hK : ∀ n, Injective (K.X n)) :
    IsIso (α.app ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj
      (((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K))) :=
  isIso_to_rightDerived_of_termwise_acyclic f _ (fun n ↦ (K.X n).2)
    (fun n ↦ have := hK n
      rightAcyclic_pushforward_of_injective_quasicoherent f (K.X n)) RF α

/-- The inclusion `QCoh(𝒪_X) ⥤ Mod(𝒪_X)`. -/
private abbrev quasicoherentModulesInclusion (X : Scheme.{u}) :
    Scheme.QuasicoherentModules X ⥤ X.Modules :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι

/-- The inclusion of the quasi-coherent modules is additive. -/
private instance additive_quasicoherentModulesInclusion (X : Scheme.{u}) :
    (quasicoherentModulesInclusion X).Additive :=
  CategoryTheory.Functor.fullSubcategoryInclusion_additive _

/-- The inclusion of the quasi-coherent modules is left exact. -/
private instance preservesFiniteLimits_quasicoherentModulesInclusion (X : Scheme.{u}) :
    PreservesFiniteLimits (quasicoherentModulesInclusion X) :=
  DCAG.AlgebraicGeometry.QuasicoherentDerived.isQuasicoherent_ι_preservesFiniteLimits X

/-- The inclusion of the quasi-coherent modules is right exact. -/
private instance preservesFiniteColimits_quasicoherentModulesInclusion (X : Scheme.{u}) :
    PreservesFiniteColimits (quasicoherentModulesInclusion X) :=
  DCAG.AlgebraicGeometry.QuasicoherentDerived.isQuasicoherent_ι_preservesFiniteColimits X

/-- On homotopy categories the direct image of quasi-coherent modules followed by the inclusion is
the inclusion followed by the direct image of modules. -/
private def mapHomotopyCategoryInclusionPushforwardIso :
    (quasicoherentPushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (quasicoherentModulesInclusion Y).mapHomotopyCategory (ComplexShape.up ℤ) ≅
      (quasicoherentModulesInclusion X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ) :=
  Functor.mapHomotopyCategoryCompIso
      (Iso.refl (quasicoherentPushforward f ⋙ quasicoherentModulesInclusion Y)) (ComplexShape.up ℤ)
        ≪≫
    (Functor.mapHomotopyCategoryCompIso
      (Iso.refl (quasicoherentModulesInclusion X ⋙ Scheme.Modules.pushforward f))
      (ComplexShape.up ℤ)).symm

/-- The natural transformation from termwise direct image `K(QCoh(𝒪_X)) ⥤ D(𝒪_Y)` to the derived
inclusion followed by `Rf_*`. -/
private def derivedInclusionPushforwardUnit :
    ((quasicoherentPushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (quasicoherentModulesInclusion Y).mapHomotopyCategory (ComplexShape.up ℤ)) ⋙
        DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ (quasicoherentModulesInclusion X).mapDerivedCategory ⋙ RF :=
  (Functor.isoWhiskerRight (mapHomotopyCategoryInclusionPushforwardIso f)
      DerivedCategory.Qh).hom ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft ((quasicoherentModulesInclusion X).mapHomotopyCategory (ComplexShape.up ℤ))
      α ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (quasicoherentModulesInclusion X).mapDerivedCategoryFactorsh.inv RF ≫
    (Functor.associator _ _ _).hom

omit [IsNoetherian Y] in
/-- `derivedInclusionPushforwardUnit` is invertible at every K-injective complex. -/
private theorem isIso_derivedInclusionPushforwardUnit_app
    (K : CochainComplex (Scheme.QuasicoherentModules X) ℤ) (hK : K.IsKInjective) :
    IsIso ((derivedInclusionPushforwardUnit f RF α).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) := by
  refine isIso_app_quotient_of_isKInjective_of_termwise_injective _ (fun K hK ↦ ?_) K hK
  have : IsIso (α.app (((quasicoherentModulesInclusion X).mapHomotopyCategory
    (ComplexShape.up ℤ)).obj
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K))) :=
    (α.isIso_app_iff_of_iso ((Functor.mapHomotopyCategoryFactors (quasicoherentModulesInclusion X)
      (ComplexShape.up ℤ)).app K)).2
      (isIso_rightDerivedUnit_app_of_termwise_injective_quasicoherent f RF α K hK)
  dsimp only [derivedInclusionPushforwardUnit, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app]
  infer_instance

/-- The natural transformation from termwise direct image `K(QCoh(𝒪_X)) ⥤ D(𝒪_Y)` to `Φ` followed by
the derived inclusion. -/
private def extensionInclusionUnit :
    ((quasicoherentPushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (quasicoherentModulesInclusion Y).mapHomotopyCategory (ComplexShape.up ℤ)) ⋙
        DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ noetherianPushforwardExtension f ⋙
        (quasicoherentModulesInclusion Y).mapDerivedCategory :=
  (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft ((quasicoherentPushforward f).mapHomotopyCategory (ComplexShape.up ℤ))
      (quasicoherentModulesInclusion Y).mapDerivedCategoryFactorsh.inv ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (noetherianPushforwardExtensionUnit f)
      (quasicoherentModulesInclusion Y).mapDerivedCategory ≫
    (Functor.associator _ _ _).hom

/-- `extensionInclusionUnit` is invertible at every K-injective complex. -/
private theorem isIso_extensionInclusionUnit_app
    (K : CochainComplex (Scheme.QuasicoherentModules X) ℤ) (hK : K.IsKInjective) :
    IsIso ((extensionInclusionUnit f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) := by
  have : IsIso ((noetherianPushforwardExtensionUnit f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) :=
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
        u, u + 1, u + 1, u + 1, u + 1, u + 1}
      (quasicoherentPushforwardToDerivedCategory f)
      (exists_quasiIso_isKInjective_quasicoherentModules X)).2
        DerivedCategory.Qh (noetherianPushforwardExtension f)
        (noetherianPushforwardExtensionUnit f) K hK
  dsimp only [extensionInclusionUnit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app]
  infer_instance

/-- **The derived direct image on quasi-coherent and on all modules** ([Stacks, Tag 09T3]). For a
morphism of Noetherian schemes the right derived functor `Φ` of direct image on quasi-coherent
modules agrees, under the comparison functors `D(QCoh) ⥤ D_QCoh`, with every right derived functor
of direct image of all modules. -/
@[stacks 09T3, no_expose]
def noetherianPushforwardExtensionComparison :
    derivedQuasicoherentComparison X ⋙
        (DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι ⋙ RF ≅
      noetherianPushforwardExtension f ⋙ derivedQuasicoherentComparison Y ⋙
        (DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherent Y.ringCatSheaf)).ι :=
  letI : ((quasicoherentModulesInclusion X).mapDerivedCategory ⋙ RF).IsRightDerivedFunctor
      (derivedInclusionPushforwardUnit f RF α)
      (HomotopyCategory.quasiIso (Scheme.QuasicoherentModules X) (ComplexShape.up ℤ)) :=
    DCAG.Injectives.KInjectiveResolution.isRightDerivedFunctor_of_isIso_app_quotient_isKInjective
      (exists_quasiIso_isKInjective_quasicoherentModules X) _ _ _
      (isIso_derivedInclusionPushforwardUnit_app f RF α)
  letI : (noetherianPushforwardExtension f ⋙
      (quasicoherentModulesInclusion Y).mapDerivedCategory).IsRightDerivedFunctor
      (extensionInclusionUnit f)
      (HomotopyCategory.quasiIso (Scheme.QuasicoherentModules X) (ComplexShape.up ℤ)) :=
    DCAG.Injectives.KInjectiveResolution.isRightDerivedFunctor_of_isIso_app_quotient_isKInjective
      (exists_quasiIso_isKInjective_quasicoherentModules X) _ _ _
      (isIso_extensionInclusionUnit_app f)
  Functor.isoWhiskerRight (derivedQuasicoherentComparisonCompι X) RF ≪≫
    Functor.rightDerivedUnique ((quasicoherentModulesInclusion X).mapDerivedCategory ⋙ RF)
      (noetherianPushforwardExtension f ⋙ (quasicoherentModulesInclusion Y).mapDerivedCategory)
      (derivedInclusionPushforwardUnit f RF α)
      (extensionInclusionUnit f)
      (HomotopyCategory.quasiIso (Scheme.QuasicoherentModules X) (ComplexShape.up ℤ)) ≪≫
    (Functor.isoWhiskerLeft (noetherianPushforwardExtension f)
      (derivedQuasicoherentComparisonCompι Y)).symm

end Comparison

end AlgebraicGeometry

end
