/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedPushforwardEtaleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackEtale
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectImage
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence

/-!
# Étale base change for the derived direct image

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `g : Y' ⟶ Y` an étale morphism, with `X' = Y'
×_Y X` and projection `f' : X' ⟶ Y'`.  Then `(Rf_* E)|_{Y'} ≅ Rf'_*(E|_{X'})`, naturally in `E`.

## Main definitions

* `AlgebraicGeometry.Space.derivedPushforwardEtaleBaseChangeIso`
* `AlgebraicGeometry.Space.derivedModulePushforwardIdIso`: `R(𝟙_X)_* ≅ 𝟭`

## Main results

* `AlgebraicGeometry.Space.isIso_etaleDerivedModuleAdjunction_counit_of_mono`: the counit `(Rj_*
  E)|_U ⟶ E` is an isomorphism for an étale monomorphism `j`

## References

* [Stacks Project, Tag 08GE](https://stacks.math.columbia.edu/tag/08GE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Square

variable {X Y X' Y' : AlgebraicSpaces B S hS} {i : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
  {g : Y' ⟶ Y}

/-- For a cartesian square `X' = Y' ×_Y X` with `Y' ⟶ Y` étale, `(Rf_* E)|_{Y'} ≅ Rf'_*(E|_{X'})`,
naturally in `E`. -/
def derivedPushforwardEtaleBaseChangeIso (sq : IsPullback i f' f g) (hg : IsEtale B S hS g.hom) :
    derivedModulePushforward B S hS f ⋙
        (etaleModulePullback.{u, u} B S hS g hg).mapDerivedCategory ≅
      (etaleModulePullback.{u, u} B S hS i
          (isEtale_of_isPullback B S hS f' i g f sq.flip hg)).mapDerivedCategory ⋙
        derivedModulePushforward B S hS f' :=
  haveI := Functor.isRightDerivedFunctor_mapDerivedCategory_of_exact
    (etaleModulePullback.{u, u} B S hS i (isEtale_of_isPullback B S hS f' i g f sq.flip hg))
  haveI := Functor.isRightDerivedFunctor_mapDerivedCategory_of_exact
    (etaleModulePullback.{u, u} B S hS g hg)
  derivedModulePushforwardEtaleRestrictIso B S hS sq hg
    (etaleModuleLowerShriekAdjunction B S hS i (isEtale_of_isPullback B S hS f' i g f sq.flip hg))
    (derivedModulePushforward B S hS f) (derivedModulePushforward B S hS f')
    _ _ (derivedModulePushforwardUnit B S hS f) (derivedModulePushforwardUnit B S hS f')
    (etaleModulePullback.{u, u} B S hS i
      (isEtale_of_isPullback B S hS f' i g f sq.flip hg)).mapDerivedCategoryFactorsh.inv
    (etaleModulePullback.{u, u} B S hS g hg).mapDerivedCategoryFactorsh.inv

end Square

/-- Restriction along the identity of `X` is the identity of `D(𝒪_X)`. -/
def etaleRestrictIdIso (X : AlgebraicSpaces B S hS) (h : IsEtale B S hS (𝟙 X : X ⟶ X).hom) :
    (etaleModulePullback.{u, u} B S hS (𝟙 X) h).mapDerivedCategory ≅
      𝟭 (DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :=
  DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
      (etaleModulePullbackIdIso B S hS h) ≪≫
    DCAG.Homology.mapDerivedCategoryIdIso

/-- The derived direct image along the identity of `X` is the identity of `D(𝒪_X)`. -/
def derivedModulePushforwardIdIso (X : AlgebraicSpaces B S hS) :
    derivedModulePushforward B S hS (𝟙 X) ≅ 𝟭 (DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :=
  have h : IsEtale B S hS (𝟙 X : X ⟶ X).hom := isEtale_id B S hS X.1
  (((etaleDerivedModuleAdjunction B S hS (𝟙 X) h).ofNatIsoLeft
    (etaleRestrictIdIso B S hS X h)).rightAdjointUniq Adjunction.id)

/-- For an étale monomorphism `j : U ⟶ X` of algebraic spaces, the counit `(Rj_* E)|_U ⟶ E` is an
isomorphism. -/
theorem isIso_etaleDerivedModuleAdjunction_counit_of_mono {U X : AlgebraicSpaces B S hS}
    (j : U ⟶ X) (hj : IsEtale B S hS j.hom) [Mono j] :
    IsIso (etaleDerivedModuleAdjunction B S hS j hj).counit := by
  have sq : IsPullback (𝟙 U) (𝟙 U) j j := IsPullback.of_horiz_isIso_mono ⟨rfl⟩
  exact (etaleDerivedModuleAdjunction B S hS j hj).isIso_counit_of_iso
    (derivedPushforwardEtaleBaseChangeIso B S hS sq hj ≪≫
      Functor.isoWhiskerRight (etaleRestrictIdIso B S hS U _) _ ≪≫ Functor.leftUnitor _ ≪≫
      derivedModulePushforwardIdIso B S hS U)

end AlgebraicGeometry.Space
