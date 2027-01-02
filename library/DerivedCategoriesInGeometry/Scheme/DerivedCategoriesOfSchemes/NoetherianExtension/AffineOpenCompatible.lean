/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/NoetherianExtension/AffineOpenCompatible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelEquivalence
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.BoundedComplexes
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DirectSummands
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Pushforward
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.LimitsOfSchemes.CanonicalDescent
public import SchemeTheory.LimitsOfSchemes.Descend
public import SchemeTheory.LimitsOfSchemes.PullbackSectionCalculus
public import SchemeTheory.LimitsOfSchemes.RestrictSections
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineOpenPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoheratorEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.NoetherianExtension.Basic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparison

/-!
# Direct images from affine opens of a Noetherian scheme

Let `X` be a Noetherian scheme and `j : U ⟶ X` the inclusion of an affine open.  The right derived
functor `Φ : D(QCoh(𝒪_U)) ⥤ D(QCoh(𝒪_X))` of `j_*` on quasi-coherent modules fits into a commutative
square `i_X ∘ Φ ≅ Rj_* ∘ i_U` with the comparison functors `i : D(QCoh) ⥤ D_QCoh` ([Stacks, Tag
09T3]), for all models of the derived categories of `U`.  This is the hypothesis of the criterion
for `i_X` to be an equivalence ([Stacks, Tag 09T6]).

## Main results

* `DCAG.DerivedQCoh.isAffineOpenPushforwardCompatible_of_isNoetherian`: this hypothesis holds for
  every Noetherian scheme.

## References

* [Stacks Project, Tag 09T6](https://stacks.math.columbia.edu/tag/09T6)
* [Stacks Project, Tag 09T3](https://stacks.math.columbia.edu/tag/09T3)
* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Perfect (derivedEquivalence)
open DCAG.AlgebraicGeometry.QuasicoherentDerived (derivedQuasicoherentComparison
  derivedQuasicoherentComparisonCompι)
open AlgebraicGeometry.AnyModel (derivedPushforward derivedPushforwardUnit)
open DCAG.DerivedModel (modelCompQIso)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.DerivedQCoh

/-! ### The standard model -/

section Standard

variable (Y : Scheme.{u})

/-- The standard model of the derived category of the `𝒪_Y`-modules. -/
private abbrev standardModulesModel :
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} Y.ringCatSheaf) :=
  HasDerivedCategory.standard _

/-- The standard model of the derived category of the quasi-coherent `𝒪_Y`-modules. -/
private abbrev standardQuasicoherentModel :
    HasDerivedCategory.{u + 1} (Scheme.QuasicoherentModules Y) :=
  HasDerivedCategory.standard _

/-- The derived functor of the inclusion `QCoh(𝒪_Y) ⥤ Mod(𝒪_Y)`, for the standard models. -/
private abbrev standardInclusionDerived :
    DerivedCategory (Scheme.QuasicoherentModules Y) ⥤
      DerivedCategory (SheafOfModules.{u} Y.ringCatSheaf) :=
  (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapDerivedCategory

/-- The derived inclusion of the quasi-coherent modules is induced by the degreewise inclusion. -/
private abbrev standardInclusionFactors :
    DerivedCategory.Q (C := Scheme.QuasicoherentModules Y) ⋙ standardInclusionDerived Y ≅
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := SheafOfModules.{u} Y.ringCatSheaf) :=
  (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapDerivedCategoryFactors

variable {Y}
variable {Z : Scheme.{u}} (f : Y ⟶ Z)

/-- The derived direct image `Rf_* : D(𝒪_Y) ⥤ D(𝒪_Z)`, for the standard models. -/
private abbrev standardDerivedPushforward :
    DerivedCategory (SheafOfModules.{u} Y.ringCatSheaf) ⥤
      DerivedCategory (SheafOfModules.{u} Z.ringCatSheaf) :=
  derivedPushforward.{u + 1} f

/-- The unit of `standardDerivedPushforward`, on cochain complexes. -/
private abbrev standardDerivedPushforwardUnit :
    (modulesPushforward f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := SheafOfModules.{u} Z.ringCatSheaf) ⟶
      DerivedCategory.Q (C := SheafOfModules.{u} Y.ringCatSheaf) ⋙
        standardDerivedPushforward f :=
  derivedPushforwardCochainUnit.{u + 1} f

/-- The derived direct image for the standard models, on `Y.Modules`. -/
private abbrev standardModulesDerivedPushforward :
    DerivedCategory Y.Modules ⥤ DerivedCategory Z.Modules :=
  derivedPushforward.{u + 1} f

/-- The unit of `standardModulesDerivedPushforward`. -/
private abbrev standardModulesDerivedPushforwardUnit :
    (Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ standardModulesDerivedPushforward f :=
  derivedPushforwardUnit.{u + 1} f

/-- Let `Q` and `Q'` be functors on cochain complexes with `Q ⋙ G ≅ Q'`, where `Q` is the
localization at the quasi-isomorphisms, and `α : F ⟶ Q' ⋙ Φ`.  If `α` is invertible at the
K-injective complexes, then `G ⋙ Φ` is a right derived functor of `F` along `Q`. -/
private theorem isRightDerivedFunctor_comp_whiskerRight_inv_of_isIso_app.{w}
    {C : Type*} [Category C] [Abelian C] [IsGrothendieckAbelian.{w} C] {H D D' : Type*}
    [Category H] [Category D] [Category D'] {F : CochainComplex C ℤ ⥤ H}
    (hF : DCAG.Injectives.KInjectiveResolution.InvertsQuasiIsoOfIsKInjective F)
    (Q : CochainComplex C ℤ ⥤ D)
    [Q.IsLocalization (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))]
    (G : D ⥤ D') {Q' : CochainComplex C ℤ ⥤ D'} (e : Q ⋙ G ≅ Q') (Φ : D' ⥤ H)
    (α : F ⟶ Q' ⋙ Φ) (hα : ∀ K : CochainComplex C ℤ, K.IsKInjective → IsIso (α.app K)) :
    (G ⋙ Φ).IsRightDerivedFunctor (α ≫ Functor.whiskerRight e.inv Φ)
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) := by
  refine (DCAG.Injectives.KInjectiveResolution.isRightDerivedFunctor_iff_isIso_app_of_isKInjective
    Q _ _ hF).2 fun K hK ↦ ?_
  have := hα K hK
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app]
  infer_instance

/-- The unit of the derived direct image is invertible at every K-injective complex. -/
private theorem isIso_standardDerivedPushforwardUnit_app
    (K : CochainComplex (SheafOfModules.{u} Y.ringCatSheaf) ℤ) (hK : K.IsKInjective) :
    IsIso ((standardDerivedPushforwardUnit f).app K) :=
  isIso_derivedPushforwardCochainUnit_app_of_isKInjective.{u + 1} f K hK

variable [IsNoetherian Y]

/-- The right derived functor `Φ : D(QCoh(𝒪_Y)) ⥤ D(QCoh(𝒪_Z))` of direct image on quasi-coherent
modules, for the standard models. -/
private abbrev standardQuasicoherentExtension :
    DerivedCategory (Scheme.QuasicoherentModules Y) ⥤
      DerivedCategory (Scheme.QuasicoherentModules Z) :=
  noetherianPushforwardExtension f

/-- The unit of `standardQuasicoherentExtension`, on cochain complexes. -/
private abbrev standardQuasicoherentExtensionUnit :
    (quasicoherentPushforward f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := Scheme.QuasicoherentModules Z) ⟶
      DerivedCategory.Q (C := Scheme.QuasicoherentModules Y) ⋙
        standardQuasicoherentExtension f :=
  cochainUnitOfHomotopyUnit (quasicoherentPushforward f) (noetherianPushforwardExtension f)
    (noetherianPushforwardExtensionUnit f)

/-- `standardQuasicoherentExtension` is a total right derived functor of direct image on
quasi-coherent modules for the quasi-isomorphisms of cochain complexes. -/
private theorem standardQuasicoherentExtension_isRightDerivedFunctor :
    (standardQuasicoherentExtension f).IsRightDerivedFunctor
      (standardQuasicoherentExtensionUnit f)
      (HomologicalComplex.quasiIso (Scheme.QuasicoherentModules Y) (ComplexShape.up ℤ)) :=
  isRightDerivedFunctor_cochainUnitOfHomotopyUnit (quasicoherentPushforward f)
    (noetherianPushforwardExtension f) (noetherianPushforwardExtensionUnit f)
    (AlgebraicGeometry.exists_quasiIso_isKInjective_quasicoherentModules Y)

/-- The unit of `standardQuasicoherentExtension` is invertible at every K-injective complex of
quasi-coherent `𝒪_Y`-modules. -/
private theorem isIso_standardQuasicoherentExtensionUnit_app
    (K : CochainComplex (Scheme.QuasicoherentModules Y) ℤ) (hK : K.IsKInjective) :
    IsIso ((standardQuasicoherentExtensionUnit f).app K) :=
  let := standardQuasicoherentExtension_isRightDerivedFunctor f
  DCAG.Injectives.KInjectiveResolution.isIso_app_of_isKInjective
    (DerivedCategory.Q (C := Scheme.QuasicoherentModules Y))
    (standardQuasicoherentExtension f) (standardQuasicoherentExtensionUnit f)
    (invertsQuasiIsoOfIsKInjective_mapHomologicalComplex (quasicoherentPushforward f)) K hK

variable [IsNoetherian Z] [QuasiCompact f] [QuasiSeparated f]

/-- The commuting square of `Φ` and `Rf_*` under the comparison functors, for the standard models,
with the derived inclusion of the quasi-coherent modules in place of the comparison functor over
`Y`. -/
private def standardComparisonSquare :
    standardInclusionDerived Y ⋙ standardDerivedPushforward f ≅
      standardQuasicoherentExtension f ⋙ derivedQuasicoherentComparison.{u + 1} Z ⋙
        (DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherent Z.ringCatSheaf)).ι :=
  letI : (standardModulesDerivedPushforward f).IsRightDerivedFunctor
      (standardModulesDerivedPushforwardUnit f)
      (HomotopyCategory.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
    inferInstanceAs ((derivedPushforward.{u + 1} f).IsRightDerivedFunctor
      (derivedPushforwardUnit.{u + 1} f)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} Y.ringCatSheaf) (ComplexShape.up ℤ)))
  Functor.isoWhiskerRight (derivedQuasicoherentComparisonCompι.{u + 1} Y).symm
      (standardDerivedPushforward f) ≪≫
    noetherianPushforwardExtensionComparison f (standardModulesDerivedPushforward f)
      (standardModulesDerivedPushforwardUnit f)

end Standard

/-! ### The two derived functors for arbitrary models -/

section ArbitraryModel

variable {Y Z : Scheme.{u}} (f : Y ⟶ Z)
  (h₁ : HasDerivedCategory.{u + 1} (SheafOfModules.{u} Y.ringCatSheaf))
  (h₂ : HasDerivedCategory.{u + 1} (Scheme.QuasicoherentModules Y))

/-- The derived inclusion for the given models followed by the comparison with the standard model of
`D(𝒪_Y)` lifts the degreewise inclusion. -/
@[instance_reducible]
private def liftingInclusionCompDerivedEquivalence :
    Localization.Lifting (DerivedCategory.Q (C := Scheme.QuasicoherentModules Y))
      (HomologicalComplex.quasiIso (Scheme.QuasicoherentModules Y) (ComplexShape.up ℤ))
      ((SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙
        @DerivedCategory.Q (SheafOfModules.{u} Y.ringCatSheaf) _ _ (standardModulesModel Y))
      ((SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapDerivedCategory ⋙
        (derivedEquivalence h₁ (standardModulesModel Y)).functor) :=
  ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapDerivedCategoryFactors
      (derivedEquivalence h₁ (standardModulesModel Y)).functor ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (modelCompQIso h₁ (standardModulesModel Y))⟩

/-- The comparison with the standard model of `D(QCoh(𝒪_Y))` followed by the derived inclusion lifts
the degreewise inclusion. -/
@[instance_reducible]
private def liftingDerivedEquivalenceCompInclusion :
    Localization.Lifting (DerivedCategory.Q (C := Scheme.QuasicoherentModules Y))
      (HomologicalComplex.quasiIso (Scheme.QuasicoherentModules Y) (ComplexShape.up ℤ))
      ((SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙
        @DerivedCategory.Q (SheafOfModules.{u} Y.ringCatSheaf) _ _ (standardModulesModel Y))
      ((derivedEquivalence h₂ (standardQuasicoherentModel Y)).functor ⋙
        standardInclusionDerived Y) :=
  ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (modelCompQIso h₂ (standardQuasicoherentModel Y))
      (standardInclusionDerived Y) ≪≫
    standardInclusionFactors Y⟩

/-- **The derived inclusion of the quasi-coherent modules is compatible with a change of model**:
the comparisons with the standard models carry the derived inclusion for the given models to the one
for the standard models. -/
private def inclusionDerivedModelIso :
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapDerivedCategory ⋙
        (derivedEquivalence h₁ (standardModulesModel Y)).functor ≅
      (derivedEquivalence h₂ (standardQuasicoherentModel Y)).functor ⋙
        standardInclusionDerived Y :=
  letI := liftingInclusionCompDerivedEquivalence h₁ h₂
  letI := liftingDerivedEquivalenceCompInclusion h₂
  Localization.liftNatIso (DerivedCategory.Q (C := Scheme.QuasicoherentModules Y))
    (HomologicalComplex.quasiIso (Scheme.QuasicoherentModules Y) (ComplexShape.up ℤ))
    ((SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙
      @DerivedCategory.Q (SheafOfModules.{u} Y.ringCatSheaf) _ _ (standardModulesModel Y))
    ((SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙
      @DerivedCategory.Q (SheafOfModules.{u} Y.ringCatSheaf) _ _ (standardModulesModel Y))
    ((SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapDerivedCategory ⋙
      (derivedEquivalence h₁ (standardModulesModel Y)).functor)
    ((derivedEquivalence h₂ (standardQuasicoherentModel Y)).functor ⋙ standardInclusionDerived Y)
    (Iso.refl _)

/-- The derived direct image `Rf_*` for the given model of `D(𝒪_Y)`: the comparison with the
standard model followed by the derived direct image for the standard model. -/
private abbrev derivedPushforwardOfModel :
    DerivedCategory (SheafOfModules.{u} Y.ringCatSheaf) ⥤
      DerivedCategory (SheafOfModules.{u} Z.ringCatSheaf) :=
  (derivedEquivalence h₁ (standardModulesModel Y)).functor ⋙ standardDerivedPushforward f

/-- The unit of `derivedPushforwardOfModel`, on cochain complexes. -/
private def derivedPushforwardOfModelUnit :
    (modulesPushforward f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := SheafOfModules.{u} Z.ringCatSheaf) ⟶
      DerivedCategory.Q (C := SheafOfModules.{u} Y.ringCatSheaf) ⋙ derivedPushforwardOfModel f h₁ :=
  standardDerivedPushforwardUnit f ≫
    Functor.whiskerRight (modelCompQIso h₁ (standardModulesModel Y)).inv
      (standardDerivedPushforward f)

/-- `derivedPushforwardOfModel` is a total right derived functor of `f_*`. -/
private theorem derivedPushforwardOfModel_isRightDerivedFunctor :
    (derivedPushforwardOfModel f h₁).IsRightDerivedFunctor (derivedPushforwardOfModelUnit f h₁)
      (HomologicalComplex.quasiIso (SheafOfModules.{u} Y.ringCatSheaf) (ComplexShape.up ℤ)) :=
  isRightDerivedFunctor_comp_whiskerRight_inv_of_isIso_app
    (invertsQuasiIsoOfIsKInjective_pushforward.{u + 1} f)
    (DerivedCategory.Q (C := SheafOfModules.{u} Y.ringCatSheaf))
    (derivedEquivalence h₁ (standardModulesModel Y)).functor
    (modelCompQIso h₁ (standardModulesModel Y))
    (standardDerivedPushforward f) _ (isIso_standardDerivedPushforwardUnit_app f)

variable [IsNoetherian Y] [QuasiCompact f] [QuasiSeparated f]

/-- The right derived functor `Φ` for the given model of `D(QCoh(𝒪_Y))`: the comparison with the
standard model followed by `Φ` for the standard model. -/
private abbrev quasicoherentExtensionOfModel :
    DerivedCategory (Scheme.QuasicoherentModules Y) ⥤
      DerivedCategory (Scheme.QuasicoherentModules Z) :=
  (derivedEquivalence h₂ (standardQuasicoherentModel Y)).functor ⋙ standardQuasicoherentExtension f

/-- The unit of `quasicoherentExtensionOfModel`, on cochain complexes. -/
private def quasicoherentExtensionOfModelUnit :
    (quasicoherentPushforward f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := Scheme.QuasicoherentModules Z) ⟶
      DerivedCategory.Q (C := Scheme.QuasicoherentModules Y) ⋙
        quasicoherentExtensionOfModel f h₂ :=
  standardQuasicoherentExtensionUnit f ≫
    Functor.whiskerRight (modelCompQIso h₂ (standardQuasicoherentModel Y)).inv
      (standardQuasicoherentExtension f)

/-- `quasicoherentExtensionOfModel` is a total right derived functor of direct image on
quasi-coherent modules. -/
private theorem quasicoherentExtensionOfModel_isRightDerivedFunctor :
    (quasicoherentExtensionOfModel f h₂).IsRightDerivedFunctor
      (quasicoherentExtensionOfModelUnit f h₂)
      (HomologicalComplex.quasiIso (Scheme.QuasicoherentModules Y) (ComplexShape.up ℤ)) :=
  isRightDerivedFunctor_comp_whiskerRight_inv_of_isIso_app
    (invertsQuasiIsoOfIsKInjective_mapHomologicalComplex (quasicoherentPushforward f))
    (DerivedCategory.Q (C := Scheme.QuasicoherentModules Y))
    (derivedEquivalence h₂ (standardQuasicoherentModel Y)).functor
    (modelCompQIso h₂ (standardQuasicoherentModel Y)) (standardQuasicoherentExtension f) _
    (isIso_standardQuasicoherentExtensionUnit_app f)

variable [IsNoetherian Z]

/-- **The commuting square of `Φ` and `Rf_*` for arbitrary models of `D(QCoh(𝒪_Y))` and `D(𝒪_Y)`**:
`Φ` followed by the comparison functor over `Z` and the inclusion into `D(𝒪_Z)` agrees with the
comparison functor over `Y`, the inclusion into `D(𝒪_Y)` and `Rf_*`. -/
private def comparisonSquareOfModel :
    quasicoherentExtensionOfModel f h₂ ⋙ derivedQuasicoherentComparison.{u + 1} Z ⋙
        (DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherent Z.ringCatSheaf)).ι ≅
      derivedQuasicoherentComparison.{u + 1} Y ⋙
        (DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherent Y.ringCatSheaf)).ι ⋙ derivedPushforwardOfModel f h₁ :=
  Functor.isoWhiskerLeft (derivedEquivalence h₂ (standardQuasicoherentModel Y)).functor
      (standardComparisonSquare f).symm ≪≫
    Functor.isoWhiskerRight (inclusionDerivedModelIso h₁ h₂).symm
      (standardDerivedPushforward f) ≪≫
    Functor.isoWhiskerRight (derivedQuasicoherentComparisonCompι.{u + 1} Y).symm
      (derivedPushforwardOfModel f h₁)

end ArbitraryModel

/-! ### Affine opens of a Noetherian scheme -/

/-- **On a Noetherian scheme the derived direct images along affine opens agree on quasi-coherent
and on all modules.** For every affine open `j : U ⟶ X` there are total right derived functors
`Rj_* : D(𝒪_U) ⥤ D(𝒪_X)` and `Φ : D(QCoh(𝒪_U)) ⥤ D(QCoh(𝒪_X))` of `j_*` that fit into the
commutative square `i_X ∘ Φ ≅ Rj_* ∘ i_U`.
-/
theorem isAffineOpenPushforwardCompatible_of_isNoetherian (X : Scheme.{u}) [IsNoetherian X] :
    IsAffineOpenPushforwardCompatible.{u + 1} X := by
  intro U hU _ _ h₁ h₂
  have : IsAffine U.toScheme := hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : TopologicalSpace.NoetherianSpace U := noetherianSpace_of_isAffineOpen U hU
  have : CompactSpace U := TopologicalSpace.NoetherianSpace.compactSpace U
  have : IsNoetherian U.toScheme := {}
  exact ⟨derivedPushforwardOfModel U.ι h₁, derivedPushforwardOfModelUnit U.ι h₁,
    quasicoherentExtensionOfModel U.ι h₂, quasicoherentExtensionOfModelUnit U.ι h₂,
    derivedPushforwardOfModel_isRightDerivedFunctor U.ι h₁,
    quasicoherentExtensionOfModel_isRightDerivedFunctor U.ι h₂,
    ⟨comparisonSquareOfModel U.ι h₁ h₂⟩⟩

end DCAG.DerivedQCoh

end
