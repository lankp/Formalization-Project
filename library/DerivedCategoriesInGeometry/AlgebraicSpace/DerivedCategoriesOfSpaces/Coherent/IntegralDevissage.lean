/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafCoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardExactSequence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedModules
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ClosedImmersionCoherentEquivalence
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageFiltration
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageHigherRank
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.IdealSupport
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.IntegralNoetherian
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.NoetherianPermanence
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.Regular
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardSupport
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ClosedImmersionPushforward
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Bounded
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.SingleModule
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperClosedSubsetUnion
import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
import Preliminaries.DerivedCategories.FinitelyBuilt
import Preliminaries.ModulesOnSites.LocallyBijective
import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Basic
import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
import SchemeTheory.GroupoidSchemes.InvariantSubobject
import SchemeTheory.Schemes.IdealSheafComapMul
import TriangulatedCategories.TStructure.CohomologyDevissage

/-!
# Dévissage by structure sheaves of integral closed subspaces

Let `X` be a Noetherian algebraic space, `Z` a closed subset of `|X|` and `P` a triangulated
subcategory of `D(X)` which does not contain `D^b_{coh,Z}(X)`.  Then there is an integral closed
subspace `i : W ⟶ X` with `|W| ⊆ Z` such that `i_*𝒪_W` does not lie in `P`, but `P` contains
`D^b_{coh,T}(X)` for every closed proper subset `T` of `|W|`.

## Main results

* `DCAG.AlgebraicSpace.dbCohSupported_le_iff`: a triangulated subcategory contains
  `D^b_{coh,T}(X)` if and only if it contains the coherent modules supported in `T`.
* `DCAG.AlgebraicSpace.exists_isIntegralSpace_not_structureSheafPushforward`: the dévissage.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, the proof of
  Theorem 3.11.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 07UR.

## Tags

dévissage, coherent module, integral closed subspace, support, triangulated subcategory
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.DirectImageLocalization (singleAt dbCohSupported_singleAt)
open DCAG.Perfectness (isNoetherianSpace_of_isClosedImmersion)

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}
  (P : ObjectProperty (D B S hS X)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

/-- Let `X` be a Noetherian algebraic space.  A triangulated subcategory of `D(X)` contains
`D^b_{coh,T}(X)` if and only if it contains every coherent module supported in `T`: every bounded
complex is a finite iterated extension of shifts of its cohomology sheaves. -/
theorem dbCohSupported_le_iff (hX : IsNoetherianSpace X) {T : Set (Pts X)} :
    DbCohSupported X T ≤ P ↔ ∀ M : Space.Modules.{u, u} B S hS X.1 X.2,
      IsCoherent B S hS X.1 X.2 M → supportedModules B S hS X T M →
        P ((DerivedCategory.singleFunctor _ 0).obj M) := by
  refine ⟨fun h M hM hs ↦ h _
      (dbCohSupported_singleAt hX 0 ((Duality.coh_iff_isCoherent X M).2 hM) hs),
    fun h E ⟨hE, hs⟩ ↦ ?_⟩
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hE.1.1
  refine DerivedCategory.TStructure.t.prop_of_bounded_of_forall_cohomology P
    ⟨⟨a, (DerivedCategory.isGE_iff E a).2 ha⟩, b, (DerivedCategory.isLE_iff E b).2 hb⟩ fun n ↦
      P.prop_of_iso ((DerivedCategory.cohomologyIsoSingleHomology _ n).app E).symm ?_
  exact h _ (((BaseChange.dbCoh_iff_of_isNoetherian hX E).1 hE).2 n)
    (Set.iUnion_subset_iff.1 hs n)

/-- A triangulated subcategory contains the middle term of a short exact sequence of modules if it
contains the outer ones. -/
private theorem prop_single_X₂ {E : ShortComplex (Space.Modules.{u, u} B S hS X.1 X.2)}
    (hE : E.ShortExact) (h₁ : P ((DerivedCategory.singleFunctor _ 0).obj E.X₁))
    (h₃ : P ((DerivedCategory.singleFunctor _ 0).obj E.X₃)) :
    P ((DerivedCategory.singleFunctor _ 0).obj E.X₂) :=
  P.ext_of_isTriangulatedClosed₂ _ hE.singleTriangle_distinguished h₁ h₃

/-- A triangulated subcategory contains the first term of a short exact sequence of modules if it
contains the other ones. -/
private theorem prop_single_X₁ {E : ShortComplex (Space.Modules.{u, u} B S hS X.1 X.2)}
    (hE : E.ShortExact) (h₂ : P ((DerivedCategory.singleFunctor _ 0).obj E.X₂))
    (h₃ : P ((DerivedCategory.singleFunctor _ 0).obj E.X₃)) :
    P ((DerivedCategory.singleFunctor _ 0).obj E.X₁) :=
  P.ext_of_isTriangulatedClosed₁ _ hE.singleTriangle_distinguished h₂ h₃

/-- Let `M` be a coherent module on a Noetherian algebraic space `X`, supported in `T` and not in
the triangulated subcategory `P`.  Then there is a quasi-coherent sheaf of ideals `I` on an integral
closed subspace `i : W ⟶ X` such that `i_* I` is supported in `T` and not in `P`.  Indeed `M` has a
finite filtration whose successive quotients are of the form `i_* I`
(`AlgebraicGeometry.Space.hasIdealDevissage_of_isCoherent`, [Stacks, Tag 07UR]), and one of them is
not in `P`. -/
private theorem exists_ideal_not_prop (hX : IsNoetherianSpace X) {T : Set (Pts X)}
    {M : Space.Modules.{u, u} B S hS X.1 X.2} (hM : IsCoherent B S hS X.1 X.2 M)
    (hs : supportedModules B S hS X T M) (h : ¬ P ((DerivedCategory.singleFunctor _ 0).obj M)) :
    ∃ (W : AlgebraicSpaces B S hS) (i : W ⟶ X) (_ : IsClosedImmersion B S hS i.hom)
      (_ : IsIntegralSpace B S hS W.1) (I : QuasicoherentIdeals B S hS W),
      supportedModules B S hS X T ((modulePushforward B S hS i).obj I.1.toSheafOfModules) ∧
      ¬ P ((DerivedCategory.singleFunctor _ 0).obj
        ((modulePushforward B S hS i).obj I.1.toSheafOfModules)) := by
  have := supportedModules_isSerreClass B S hS X T
  obtain ⟨n, G, hG, hzero, hiso, -, hstep⟩ :=
    hasIdealDevissage_of_isCoherent B S hS X hX M hM
  by_contra hc
  push Not at hc
  let e : (G (Fin.last n) : Space.Modules.{u, u} B S hS X.1 X.2) ≅ M := asIso (G (Fin.last n)).arrow
  refine h (P.prop_of_iso ((DerivedCategory.singleFunctor _ 0).mapIso e) ?_)
  refine Fin.induction (P.prop_of_isZero ((DerivedCategory.singleFunctor _ 0).map_isZero hzero))
    (fun j ih ↦ ?_) (Fin.last n)
  obtain ⟨Z, hZ, hint, I, q, hq, ⟨hcol⟩⟩ := hstep j
  have hE : (ShortComplex.mk _ q hq).ShortExact :=
    .mk' (ShortComplex.exact_of_g_is_cokernel _ hcol) inferInstance (epi_of_isColimit_cofork hcol)
  have := hE.epi_g
  refine prop_single_X₂ P hE ih (hc (closedSubfunctorSpace B S hS hZ) (closedSubfunctorι B S hS hZ)
    hZ.2 ⟨hint.1, ?_, hint.2⟩ I ?_)
  · exact isDecentSpace_of_isNoetherianSpace (isNoetherianSpace_of_isClosedImmersion hX _ hZ.2)
  · exact ObjectProperty.prop_of_epi _ q (ObjectProperty.prop_of_mono _ (G j.succ).arrow hs)

/-- Let `i : W ⟶ X` be an integral closed subspace and `I` a nonzero quasi-coherent sheaf of ideals
on `W`.  Then `i_* I` is supported in `T` if and only if `|W| ⊆ T`. -/
private theorem supportedModules_modulePushforward_ideal_iff (hX : IsNoetherianSpace X)
    {W : AlgebraicSpaces B S hS} {i : W ⟶ X} (hi : IsClosedImmersion B S hS i.hom)
    (hW : IsIntegralSpace B S hS W.1) (I : QuasicoherentIdeals B S hS W) (hI : I.1 ≠ ⊥)
    {T : Set (Pts X)} :
    supportedModules B S hS X T ((modulePushforward B S hS i).obj I.1.toSheafOfModules) ↔
      Set.range (ptsMap i) ⊆ T := by
  refine ⟨fun h ↦ ?_, (supportOfSheaf_modulePushforward_subset_of_isClosed B S hS i _ _
    (isClosedEmbedding_ptsMap_of_isClosedImmersion i hi).isClosed_range fun y _ ↦ ⟨y, rfl⟩).trans⟩
  have hsupp :=
    moduleSupportSet_ideal_eq_univ hW hI (isNoetherianSpace_of_isClosedImmersion hX i hi)
  exact (Set.image_univ.symm.subset.trans (Set.image_mono hsupp.symm.subset)).trans
    ((image_supportOfSheaf_subset_supportOfSheaf_modulePushforward B S hS i hi _).trans h)

/-- Let `i : W ⟶ X` be an integral closed subspace, `I` a nonzero quasi-coherent sheaf of ideals on
`W` and `P` a triangulated subcategory which contains `D^b_{coh,T}(X)` for every closed subset
`T ≠ |W|` of `|W|`.  If `P` contains `i_*𝒪_W`, then it contains `i_* I`: the support of `𝒪_W / I`
is a proper closed subset. -/
private theorem prop_ideal_of_prop_structureSheafPushforward (hX : IsNoetherianSpace X)
    {W : AlgebraicSpaces B S hS} {i : W ⟶ X} (hi : IsClosedImmersion B S hS i.hom)
    (hW : IsIntegralSpace B S hS W.1) (I : QuasicoherentIdeals B S hS W) (hI : I.1 ≠ ⊥)
    (h : ∀ T : Set (Pts W), IsClosed T → T ≠ Set.univ → DbCohSupported X (ptsMap i '' T) ≤ P)
    (hO : P ((DerivedCategory.singleFunctor _ 0).obj (structureSheafPushforward B S hS i))) :
    P ((DerivedCategory.singleFunctor _ 0).obj
      ((modulePushforward B S hS i).obj I.1.toSheafOfModules)) := by
  have hWn := isNoetherianSpace_of_isClosedImmersion hX i hi
  have : Fact _ := ⟨hWn.2.2⟩
  obtain ⟨η, hη, -⟩ := existsUnique_isGenericPoint hWn hW
  let Q := cokernel (C := Space.Modules.{u, u} B S hS W.1 W.2) I.1.ι
  have hQ : IsCoherent B S hS W.1 W.2 Q := isCoherent_cokernel B S hS W.1 W.2
    (isCoherent_idealSheaf B S hS W.1 W.2 I.1 I.2) (isCoherent_structureSheaf B S hS W.1 W.2) _
  have hE : (ShortComplex.mk I.1.ι (cokernel.π I.1.ι) (cokernel.condition _)).ShortExact :=
    .mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
  refine prop_single_X₁ P (shortExact_modulePushforward_of_isClosedImmersion i hi hE) hO ?_
  have hQs := isClosed_moduleSupportSet B S hS W Q hQ
  exact (dbCohSupported_le_iff P hX).1 (h _ hQs fun hu ↦
    notMem_moduleSupportSet_cokernel_ideal hW hI hWn hη (hu ▸ Set.mem_univ η)) _
      (isCoherent_modulePushforward_of_isClosedImmersion B S hS hX.2.2 i hi _ hQ)
      (supportOfSheaf_modulePushforward_subset_of_isClosed B S hS i _ _
        ((isClosedEmbedding_ptsMap_of_isClosedImmersion i hi).isClosedMap _ hQs)
        (Set.subset_preimage_image _ _))

/-- The direct image of the zero ideal is zero. -/
private lemma isZero_modulePushforward_of_eq_bot {W : AlgebraicSpaces B S hS} (i : W ⟶ X)
    {I : QuasicoherentIdeals B S hS W} (h : I.1 = ⊥) :
    IsZero ((modulePushforward B S hS i).obj I.1.toSheafOfModules) := by
  have := modulePushforward_additive B S hS i
  rw [h]
  exact Functor.map_isZero _ (SheafOfModules.Submodule.isZero_toSheafOfModules_bot _)

/-- **Dévissage to the structure sheaf of an integral closed subspace.**  Let `X` be a Noetherian
algebraic space, `Z` a closed subset of `|X|` and `P` a triangulated subcategory of `D(X)` which
does not contain `D^b_{coh,Z}(X)`.  Then there is an integral closed subspace `i : W ⟶ X` with `|W|
⊆ Z` such that `i_*𝒪_W` does not lie in `P` and `P` contains `D^b_{coh,T}(X)` for every closed
subset `T ≠ |W|` of `|W|`.  This is a step of the proof of [Lan26m, Theorem 3.11]. -/
theorem exists_isIntegralSpace_not_structureSheafPushforward (hX : IsNoetherianSpace X)
    {Z : Set (Pts X)} (hZ : IsClosed Z) (h : ¬ DbCohSupported X Z ≤ P) :
    ∃ (W : AlgebraicSpaces B S hS) (i : W ⟶ X), IsClosedImmersion B S hS i.hom ∧
      IsIntegralSpace B S hS W.1 ∧ Set.range (ptsMap i) ⊆ Z ∧
      ¬ P ((DerivedCategory.singleFunctor _ 0).obj (structureSheafPushforward B S hS i)) ∧
      ∀ T : Set (Pts W), IsClosed T → T ≠ Set.univ → DbCohSupported X (ptsMap i '' T) ≤ P := by
  have : NoetherianSpace (Pts X) :=
    noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS X.1 X.2 hX.1 hX.2.2
  obtain ⟨T, ⟨hTZ, hT⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Closeds (Pts X)))
    {T | (T : Set (Pts X)) ⊆ Z ∧ ¬ DbCohSupported X T ≤ P} ⟨⟨Z, hZ⟩, subset_rfl, h⟩
  obtain ⟨M, hM, hMs, hMP⟩ : ∃ M : Space.Modules.{u, u} B S hS X.1 X.2,
      IsCoherent B S hS X.1 X.2 M ∧ supportedModules B S hS X T M ∧
        ¬ P ((DerivedCategory.singleFunctor _ 0).obj M) := by
    simpa [dbCohSupported_le_iff P hX] using hT
  obtain ⟨W, i, hi, hW, I, hIs, hIP⟩ := exists_ideal_not_prop P hX hM hMs hMP
  have hWn := isNoetherianSpace_of_isClosedImmersion hX i hi
  have : Fact _ := ⟨hWn.2.2⟩
  have hie := isClosedEmbedding_ptsMap_of_isClosedImmersion i hi
  have hI : I.1 ≠ ⊥ := fun h₀ ↦ hIP (P.prop_of_isZero
    ((DerivedCategory.singleFunctor _ 0).map_isZero (isZero_modulePushforward_of_eq_bot i h₀)))
  -- the support of `i_* I` is `|W|`, and it is `T` by minimality
  have hTW : Set.range (ptsMap i) = T := by
    have h₁ := (supportedModules_modulePushforward_ideal_iff hX hi hW I hI).1 hIs
    refine by_contra fun hne ↦ hmin ⟨_, hie.isClosed_range⟩
      ⟨h₁.trans hTZ, fun hle ↦ hIP ?_⟩ (h₁.ssubset_of_ne hne)
    exact (dbCohSupported_le_iff P hX).1 hle _
      (isCoherent_modulePushforward_of_isClosedImmersion B S hS hX.2.2 i hi _
        (isCoherent_idealSheaf B S hS W.1 W.2 I.1 I.2))
      ((supportedModules_modulePushforward_ideal_iff hX hi hW I hI).2 subset_rfl)
  have hsmall (T' : Set (Pts W)) (hT' : IsClosed T') (hne : T' ≠ Set.univ) :
      DbCohSupported X (ptsMap i '' T') ≤ P := by
    have hsub : ptsMap i '' T' ⊂ T :=
      hTW ▸ Set.image_univ ▸ hie.injective.image_strictMono (Set.ssubset_univ_iff.2 hne)
    exact by_contra fun hle ↦ hmin ⟨_, hie.isClosedMap _ hT'⟩ ⟨hsub.subset.trans hTZ, hle⟩ hsub
  exact ⟨W, i, hi, hW, hTW.subset.trans hTZ,
    fun hO ↦ hIP (prop_ideal_of_prop_structureSheafPushforward P hX hi hW I hI hsmall hO), hsmall⟩

end DCAG.AlgebraicSpace
