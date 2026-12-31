/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/CohomologyBaseChangeNoetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CoherentTorAmplitudePerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeNoetherianTorAmplitude
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectTensorProperSupport
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CohomologyOnSites.PseudoCoherent.StrictlyPerfectApproximations
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.TorAmplitude.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernelsOfSize

/-!
# Perfectness of `Rf_*(E ⊗^L 𝒢^•)` over a Noetherian base

Let `Y` be a Noetherian algebraic space, `f : X ⟶ Y` locally of finite type, quasi-compact and
quasi-separated, `E` a perfect object of `D(𝒪_X)` and `𝒢^•` a bounded complex of coherent
`𝒪_X`-modules flat over `Y` with support proper over `Y`. Then `Rf_*(E ⊗^L 𝒢^•)` is a perfect
object of `D(𝒪_Y)`.

## Main results

* `AlgebraicGeometry.Space.isPerfect_derivedModulePushforward_tensor_of_isNoetherian`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- On a quasi-compact and locally Noetherian `X`, `E ⊗^L 𝒢^•` lies in `D^b_{Coh}(𝒪_X)` for `E`
perfect and `𝒢^•` a bounded complex of coherent modules flat over `Y`. -/
theorem derivedCategoryBBounded_isCoherent_tensor_of_isPerfect (f : X ⟶ Y)
    (hXN : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E)
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ)
    (hGb : {i : ℤ | ¬ IsZero (G.X i)}.Finite) (hGcoh : ∀ n, IsCoherent B S hS X.1 X.2 (G.X n))
    (hflat : ∀ n x, IsFlatOverAtGeometricPoint B S hS f (G.X n) x) :
    DerivedCategoryB.derivedCategoryBBounded (isCoherent.{u, u} B S hS X.1 X.2)
      (((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G)) := by
  obtain ⟨a, ha⟩ := hGb.bddBelow
  obtain ⟨b, hb⟩ := hGb.bddAbove
  obtain ⟨m₁, hm₁⟩ := exists_isGE_smallEtaleDerivedTensor_of_isFlatOver f hXqc E hE G hGb a
    (fun i hi ↦ not_not.1 fun h ↦ (ha h).not_gt hi) hflat
  obtain ⟨m₂, hm₂⟩ := exists_isLE_smallEtaleDerivedTensor_of_isPerfect hXqc E hE G b
    (fun i hi ↦ not_not.1 fun h ↦ (hb h).not_gt hi)
  exact ⟨⟨⟨m₁, (DerivedCategory.isGE_iff _ m₁).1 hm₁⟩, ⟨m₂, (DerivedCategory.isLE_iff _ m₂).1 hm₂⟩⟩,
    derivedCategoryB_isCoherent_tensor_of_isPerfect hXN E hE G hGb hGcoh⟩

/-- **`Rf_*(E ⊗^L 𝒢^•)` is perfect over a Noetherian base**, for `f` locally of finite type,
quasi-compact and quasi-separated, `E` perfect and `𝒢^•` a bounded complex of coherent modules
flat over `Y` with support proper over `Y`. -/
theorem isPerfect_derivedModulePushforward_tensor_of_isNoetherian
    (hY : IsNoetherian B S hS Y.1) (f : X ⟶ Y) (hft : IsLocallyOfFiniteType B S hS f.hom)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E)
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ)
    (hGb : {i : ℤ | ¬ IsZero (G.X i)}.Finite) (hGcoh : ∀ n, IsCoherent B S hS X.1 X.2 (G.X n))
    (hGflat : ∀ n, IsFlatOver B S hS X.2 f.hom (G.X n))
    (hGsupp : ∀ n, HasProperSupport B S hS X.2 Y.2 f.hom hft
      ((SheafOfModules.toSheaf _).obj (G.X n))) :
    RingedSite.IsPerfect (smallEtaleRingedSite B S hS Y.1 Y.2)
      ((derivedModulePushforward B S hS f).obj
        (((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G))) := by
  set M := ((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G)
  set K := (derivedModulePushforward B S hS f).obj M
  have hXN : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V) :=
    hasEtaleLocalProperty_isLocallyNoetherian_of_isLocallyOfFiniteType B S hS X.2 Y.2 f.hom hft
      hY.2.2
  have hXqc : IsQuasiCompactSpace B S hS X.1 :=
    isQuasiCompactSpace_source_of_isQuasiCompact B S hS Y.2 hY.1 hfqc
  have hflat : ∀ n x, IsFlatOverAtGeometricPoint B S hS f (G.X n) x := fun n ↦ by
    have := (hGcoh n).toIsQuasicoherentOnSite
    exact (isFlatOver_iff_forall_isFlatOverAtGeometricPoint B S hS f (G.X n)).1 (hGflat n)
  obtain ⟨a, ha⟩ := hGb.bddBelow
  have hz : ∀ i, i < a → IsZero (G.X i) := fun i hi ↦ not_not.1 fun h ↦ (ha h).not_gt hi
  have hMb :=
    derivedCategoryBBounded_isCoherent_tensor_of_isPerfect f hXN hXqc E hE G hGb hGcoh hflat
  have hMq : QcohDerived B S hS X M := fun n ↦ (hMb.2 n).toIsQuasicoherentOnSite
  -- its direct image is bounded with coherent cohomology
  obtain ⟨⟨-, ⟨c, hc⟩⟩, hKcoh⟩ := derivedCategoryBBounded_derivedModulePushforward B S hS f hft
    hY M hMb (hasProperSupport_homology_tensor hXN f hft E hE G hGb hGcoh hGsupp)
  have hKq : QcohDerived B S hS Y K :=
    qcohDerived_derivedModulePushforward_obj B S hS f hfqc hfqs M hMq
  obtain ⟨t, ht⟩ := exists_hasTorAmplitude_derivedModulePushforward_tensor f hfqc hfqs hY.2.1
    hXqc E hE G hGb a hz hflat hMq c hc
  exact isPerfect_of_isCoherent_homology_of_hasTorAmplitude B S hS Y hY.2.2 K hKq hKcoh t c ht

end AlgebraicGeometry.Space

end
