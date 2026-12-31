/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FormalFunctionsGeometricStalk
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedModules
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Defs
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.FieldSpaceRingHom
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartFactorizationEnoughObjects
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentAscendingChain
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageBaseChangeAffineDerived
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageFlatBaseChange
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperHigherDirectImageCoherent
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeAffineChartwise
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeEtaleSquare
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeFromDegreeZero
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AnnihilatedByIdealPower
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.GenericPointChart
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.IntegralNoetherian
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Maps
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CokernelCartesian
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseAffineOpen
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedPushforwardFieldSections
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationSquareStep
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.GenericFree
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardCoherentProperSupport
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.Noetherian.CoherentHomology
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineSituation
import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
import Preliminaries.ModulesOnSites.Sheaf.SheafTensorUnitIsoLeftNaturality
import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposId
import Preliminaries.SheavesOnSpaces.RingedSpace.Thickening
import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.EventualBijective

/-!
# The generic rank of a higher direct image

Let `W` be an integral Noetherian algebraic space, `f : P ⟶ W` a proper morphism and `G` a coherent
module on `P`.  Over a nonempty open subspace of `W` the module `R^q f_* G` is free, and its rank is
the dimension of `H^q` of the fibre of `f` over the generic point with coefficients in the pullback
of `G`.

## Main results

* `DCAG.AlgebraicSpace.finrank_fieldCohomology_eq_of_iso`: over a field `k`, the module
  `R^q f_* F` is free of rank the dimension of `H^q(P, F)`.
* `DCAG.AlgebraicSpace.exists_moduleHigherPushforward_iso_biproduct`: the generic rank.

## References

* [Lan26m], the proof of Lemma 3.10 (`lem:triangulated-generic-pushforward`)
* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)

## Tags

higher direct image, generic rank, flat base change
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An additive functor to vector spaces takes the `n`-fold sum of an object with one-dimensional
value to an `n`-dimensional vector space. -/
private theorem finrank_obj_biproduct {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] {k : Type*} [Field k] (F : C ⥤ ModuleCat k) [F.Additive] (A : C)
    (e : F.obj A ≃ₗ[k] k) (n : ℕ) :
    Module.finrank k (F.obj (⨁ fun _ : Fin n ↦ A)) = n := by
  have := Functor.preservesFiniteBiproductsOfAdditive F
  let e' := (F.mapBiproduct fun _ : Fin n ↦ A) ≪≫ ModuleCat.biproductIsoPi _
  rw [(e'.toLinearEquiv.trans (LinearEquiv.piCongrRight fun _ ↦ e)).finrank_eq]
  simp

/-- Let `f : P ⟶ Spec k` be a morphism to the spectrum of a field and `F` a module on `P`.  If
`R^q f_* F` is isomorphic to the `n`-th power of the structure sheaf, the dimension of `H^q(P, F)`
over `k` is `n`. -/
theorem finrank_fieldCohomology_eq_of_iso {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))}
    {σ : Spec (.of k) ⟶ S} {P : AlgebraicSpaces B S hS} (f : P ⟶ fieldSpace hS hk σ)
    (F : Space.Modules.{u, u} B S hS P.1 P.2) (q n : ℕ)
    (e : moduleHigherPushforward B S hS f F q ≅
      ⨁ fun _ : Fin n ↦ (SheafOfModules.unit _ : Space.Modules.{u, u} B S hS _ _)) :
    Module.finrank k (fieldCohomology f F q) = n := by
  let t : fieldSpace hS hk σ ⟶ fieldSpace hS hk σ := 𝟙 _
  let G := DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
    (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS (fieldSpace hS hk σ).1 (fieldSpace hS hk σ).2).O)
  let R := ModuleCat.restrictScalars
    (smallerBaseRingHom B S hS (fieldSpace hS hk σ) k hk ⟨σ⟩ t.hom)
  have : G.Additive := DCAG.Cohomology.SiteModules.globalSectionsFunctor_additive _
  obtain ⟨e₁⟩ := nonempty_globalSections_fieldSpace_linearEquiv t fieldSpaceRingHom_id
  have h := finrank_globalSectionsHomologyDerivedModulePushforward_eq B S hS
    (V := fieldObject hS hk σ) k (Iso.refl _) (Scheme.ΓSpecIso (.of k)).inv.hom f F q
  refine h.symm.trans (.trans ?_ (finrank_obj_biproduct (G ⋙ R) _ e₁ n))
  exact ((G ⋙ R).mapIso (homologyDerivedModulePushforwardSingleIso B S hS f F 0 q q (by lia) ≪≫
    e)).toLinearEquiv.finrank_eq

section GenericPoint

variable {W P Q : AlgebraicSpaces B S hS}

/-- The inverse image of a power of the structure sheaf is this power. -/
theorem nonempty_modulePullback_biproduct_unit_iso (g : P ⟶ W) (n : ℕ) :
    Nonempty ((modulePullback B S hS g).obj (⨁ fun _ : Fin n ↦ SheafOfModules.unit _) ≅
      ⨁ fun _ : Fin n ↦ (SheafOfModules.unit _ : Space.Modules.{u, u} B S hS P.1 P.2)) := by
  have := modulePullback_additive g
  have := Functor.preservesFiniteBiproductsOfAdditive (modulePullback B S hS g)
  exact ⟨(modulePullback B S hS g).mapBiproduct _ ≪≫ biproduct.mapIso fun _ ↦
    modulePullbackUnitIso B S hS g⟩

/-- **The generic rank of a higher direct image.**  Let `W` be an integral Noetherian algebraic
space, `η` its generic point, represented by a monomorphism `r : Spec κ(η) ⟶ W`, `f : P ⟶ W` a
proper morphism, `Q` the fibre of `f` over `η`, with projections `a : Q ⟶ P` and
`b : Q ⟶ Spec κ(η)`, and `G` a coherent module on `P`.  Then `R^q f_* G` is, over an open subspace
of `W` containing `η`, isomorphic to the power of the structure sheaf whose exponent is the
dimension of `H^q(Q, a^*G)`. -/
theorem exists_moduleHigherPushforward_iso_biproduct (hW : IsNoetherianSpace W)
    (hWi : IsIntegralSpace B S hS W.1) {η : Pts W} (hη : IsGenericPoint η Set.univ)
    {r : Representative W} (hr : r.Represents η) [Mono r.hom.hom] {f : P ⟶ W} (hf : IsProperHom f)
    {a : Q ⟶ P} {b : Q ⟶ fieldSpace hS r.contained r.toBase} (sq : IsPullback a b f r.hom)
    {G : Space.Modules.{u, u} B S hS P.1 P.2} (hG : IsCoherent B S hS P.1 P.2 G) (q : ℕ) :
    ∃ (U : AlgebraicSpaces B S hS) (j : U ⟶ W) (hj : IsOpenImmersion B S hS j.hom),
      η ∈ Set.range (ptsMap j) ∧
      Nonempty ((etaleModulePullback B S hS j (isEtale_of_isOpenImmersion B S hS hj)).obj
          (moduleHigherPushforward B S hS f G q) ≅
        ⨁ fun _ : Fin (Module.finrank r.carrier
            (fieldCohomology b ((modulePullback B S hS a).obj G) q)) ↦
          (SheafOfModules.unit _ : Space.Modules.{u, u} B S hS U.1 U.2)) := by
  have : Nonempty (Pts W) := ⟨η⟩
  obtain ⟨U, j, hj, n, hne, ⟨e⟩⟩ := exists_isOpenImmersion_etaleModulePullback_iso_biproduct hW
    ((isIntegralSpace_iff hW).1 hWi).1 (G := moduleHigherPushforward B S hS f G q)
    (isCoherent_higherDirectImage_of_isProper B S hS f hf hW.2.2 G hG q)
  have hηj : η ∈ Set.range (ptsMap j) := (hη.mem_open_set_iff
    (isOpen_range_pointsMap_of_isOpenImmersion B S hS _ hj)).2 (by simpa using hne)
  obtain ⟨t', ht'⟩ := factorsThrough_isOpenImmersion B S hS W.2 r.space.2 j.hom hj r.hom.hom <| by
    rintro _ ⟨z, rfl⟩
    exact (congrArg (· ∈ Set.range (ptsMap j))
      ((BaseChange.ptsMap_hom_eq r z).trans hr)).mpr hηj
  let t : r.space ⟶ U := ObjectProperty.homMk t'
  have ht : t ≫ j = r.hom := ObjectProperty.hom_ext _ ht'
  have hiso := isIso_higherDirectImageBaseChangeMap_of_isFlat sq
    (isFlatHom_of_isGenericPoint hW hWi hη hr) hf.2.1.2
    (isQuasiSeparated_of_isSeparated B S hS hf.1) G hG.toIsQuasicoherentOnSite q
  let e₁ : (modulePullback B S hS r.hom).obj (moduleHigherPushforward B S hS f G q) ≅
      moduleHigherPushforward B S hS b ((modulePullback B S hS a).obj G) q := @asIso _ _ _ _ _ hiso
  obtain ⟨e₂⟩ := nonempty_modulePullback_biproduct_unit_iso t n
  have hn := finrank_fieldCohomology_eq_of_iso b ((modulePullback B S hS a).obj G) q n
    (e₁.symm ≪≫ (eqToIso (by rw [ht]) ≪≫ (modulePullbackCompIso B S hS t j).symm.app _) ≪≫
      (modulePullback B S hS t).mapIso ((modulePullbackIsoEtaleModulePullback B S hS j
        (isEtale_of_isOpenImmersion B S hS hj)).app _ ≪≫ e) ≪≫ e₂)
  exact ⟨U, j, hj, hηj, ⟨hn ▸ e⟩⟩

end GenericPoint

end DCAG.AlgebraicSpace
