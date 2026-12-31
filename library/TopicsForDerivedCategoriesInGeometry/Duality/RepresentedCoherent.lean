/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.RepresentedCoherentEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Bounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.QcqsCompactGeneration
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.C1764Prereq.RepresentedRightAdjointHomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.RepresentedRightAdjointDuality
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.Coherence
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.RepresentedPushforward
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CompactlySupportedCohomology.LowerShriekAdjunction
public import TopicsForDerivedCategoriesInGeometry.Duality.EtaleShriek
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.Basic
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.DplusCoh

/-!
# `p^×` preserves `D^+_coh` for a proper morphism of represented spaces

For a scheme `T₀` with algebraic space `h_T`, the pullback `ε^*` from the Zariski to the small étale
topos gives an equivalence `D_QCoh(𝒪_{T₀}) ≌ D_qc(h_T)` ([Stacks, Tag 071Q]), called the
*comparison equivalence* below.  Through it the statement for a proper morphism of schemes gives
that for the morphism of algebraic spaces, a step of GL26 **Lemma 5.15**
(`lem:upper_shriek_coherent_cohomology`). The functor `ε^*` compares
the Zariski topos of a scheme `T₀` with the small étale topos of `h_T`; it reflects zero by
`isZero_representedZariskiPullback_iff`
(`AlgebraicSpace/WeakApproximability/RepresentedPushforward.lean`).

The proofs use AxiomMath's `derivedCategoryBPlus_upperShriek`, `upperShriekProperIso` and
`isCoherent_representedQuasicoherentSchemeEquivalence_iff`.

## Main results

* `derivedCategoryBPlus_twistedInverseImage_of_isProper`: for a proper morphism `f` of Noetherian
  schemes, the right adjoint `f^×` of `Rf_*` on `D_QCoh` preserves `D^+_Coh`
  ([Stacks, Tag 0AU1]).
* `coh_representedZariskiPullback_iff`: `ε^*` preserves and reflects coherence of quasi-coherent
  modules.
* `coh_of_iso`: `coh X` is closed under isomorphisms.
* `isZero_homology_representedDuality_iff`: the comparison equivalence preserves and reflects the
  vanishing of a cohomology sheaf.
* `dplusCoh_representedDuality_iff`: `D^+_coh(h_T)` corresponds to `D^+_Coh(𝒪_{T₀})` under the
  comparison equivalence.
* `dplusCoh_representedRightAdjoint`: for `g : T' ⟶ T` with `g₀` proper between Noetherian schemes,
  the right adjoint of `R(h_g)_*` on `D_qc` preserves `D^+_coh`; it is `g₀^×` under the comparison
  equivalences (`representedRightAdjointIso`).

## References

* [GL26] Lemma 5.15.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 01BV, 071Q, 07UA, 0A9E, 0AU1, 0E55,
  0E6E.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DCAG.Duality

open DCAG.WeakApproximability

universe u

section Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open DCAG.Duality

/-- **`f^×` preserves `D^+_Coh` for a proper morphism of schemes** ([Stacks, Tag 0AU1]):
for `f : X ⟶ Y` proper between Noetherian schemes, `f^×` maps `D^+_Coh(𝒪_Y)` into `D^+_Coh(𝒪_X)`.
Here `D_QCoh` is the model on which AxiomMath constructs the right adjoint `f^×` of `Rf_*`. -/
theorem derivedCategoryBPlus_twistedInverseImage_of_isProper {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsNoetherian X] [IsNoetherian Y] [IsProper f] (E : quasiCoherentDerivedCategory Y)
    (hE : DerivedCategoryB.derivedCategoryBPlus
      (fun M : Y.Modules ↦ _root_.SheafOfModules.IsCoherent M) E.obj) :
    DerivedCategoryB.derivedCategoryBPlus (fun M : X.Modules ↦ _root_.SheafOfModules.IsCoherent M)
      ((twistedInverseImage f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj
        E).obj := by
  let f' : FTS.mk f ⟶ FTS.mk (𝟙 Y) :=
    MorphismProperty.Over.homMk f (Category.comp_id f) trivial
  have : IsProper f'.left := ‹IsProper f›
  have h := derivedCategoryBPlus_upperShriek f' (properCompactification f') E hE
  exact (DerivedCategoryB.derivedCategoryBPlus_isClosedUnderIsomorphisms _
    (WeakSerre.isWeakSerre_of_isWeakSerreClass _)).of_iso
      ((ObjectProperty.ι _).mapIso ((upperShriekProperIso f').app _)) h

end Scheme

section Transfer

attribute [local instance 20000] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance 100] HasDerivedCategory.standard
attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

open AlgebraicGeometry.Space AlgebraicGeometry.C1764Prereq

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (T : BigFppfOver B S hS)

/-- **Coherence under `ε^*`**: for `T₀` locally Noetherian, a quasi-coherent `𝒪_{T₀}`-module `N`
is coherent if and only if `ε^*N` is coherent on `h_T` (`ε^*` is the associated module transported
to `h_T`; AxiomMath's `isCoherent_representedQuasicoherentSchemeEquivalence_iff`, Stacks 07UA,
01BV). -/
theorem coh_representedZariskiPullback_iff
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    (N : ((BigFppfOver.toScheme B S hS).obj T).Modules) (hN : N.IsQuasicoherent) :
    AlgebraicSpace.coh (representedSpace T)
        ((representedZariskiModulePullback B S hS T).obj N) ↔
      _root_.SheafOfModules.IsCoherent N := by
  let e := (representedZariskiModulePullbackAssociatedModuleIso
    B S hS T).app N
  have key := isCoherent_representedQuasicoherentSchemeEquivalence_iff B S hS T ⟨N, hN⟩
  refine (coh_iff_isCoherent (representedSpace T) _).trans (Iff.trans ?_ key)
  constructor
  · intro h
    exact { toIsQuasicoherentOnSite := SheafOfModules.IsQuasicoherentOnSite.of_iso e
              h.toIsQuasicoherentOnSite
            toIsCoherentOnSite := DCAG.SheafOfModules.isCoherentOnSite_of_iso e
              h.toIsCoherentOnSite }
  · intro h
    exact { toIsQuasicoherentOnSite := SheafOfModules.IsQuasicoherentOnSite.of_iso e.symm
              h.toIsQuasicoherentOnSite
            toIsCoherentOnSite := DCAG.SheafOfModules.isCoherentOnSite_of_iso e.symm
              h.toIsCoherentOnSite }

/-- `coh X` is closed under isomorphisms. -/
theorem coh_of_iso {X : AlgebraicSpaces B S hS}
    {M M' : AlgebraicGeometry.Space.Modules.{u, u} B S hS X.1 X.2}
    (e : M ≅ M') (h : AlgebraicSpace.coh X M) : AlgebraicSpace.coh X M' :=
  AlgebraicSpace.coh_iff.2
    ⟨SheafOfModules.IsQuasicoherentOnSite.of_iso e (AlgebraicSpace.coh_iff.1 h).1,
      DCAG.SheafOfModules.isCoherentOnSite_of_iso e (AlgebraicSpace.coh_iff.1 h).2⟩

/-- The comparison equivalence `D_QCoh(𝒪_{T₀}) ≌ D_qc(h_T)` preserves and reflects the vanishing
of a cohomology sheaf: the cohomology sheaf of the image of `M` is `ε^*` of that of `M`
(`representedDualityHomologyIso`), and `ε^*` reflects zero on quasi-coherent modules. -/
theorem isZero_homology_representedDuality_iff
    (M : DCAG.Duality.quasiCoherentDerivedCategory ((BigFppfOver.toScheme B S hS).obj T))
    (n : ℤ) :
    IsZero ((@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) n).obj
        ((representedDualityQuasicoherentDerivedEquivalence B S hS T).functor.obj M).obj) ↔
      IsZero ((DerivedCategory.homologyFunctor ((BigFppfOver.toScheme B S hS).obj T).Modules n).obj
        M.obj) :=
  ⟨fun h ↦ (isZero_representedZariskiPullback_iff T _ (M.property n)).1
      (h.of_iso (representedDualityHomologyIso T M n).symm),
    fun h ↦ ((isZero_representedZariskiPullback_iff T _ (M.property n)).2 h).of_iso
      (representedDualityHomologyIso T M n)⟩

/-- **`D^+_coh` across Stacks 071Q**: for `T₀` locally Noetherian and `M ∈ D_QCoh(𝒪_{T₀})`, the
image of `M` in `D_qc(h_T)` under the equivalence of Stacks 071Q
(`representedDualityQuasicoherentDerivedEquivalence`) lies in `D^+_coh(h_T)` if and only if `M`
lies in `D^+_Coh(𝒪_{T₀})`: in each degree the cohomology sheaf of the image is `ε^*` of that of
`M` (`representedDualityHomologyIso`), and `ε^*` reflects zero and coherence on quasi-coherent
modules. -/
theorem dplusCoh_representedDuality_iff
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    (M : DCAG.Duality.quasiCoherentDerivedCategory ((BigFppfOver.toScheme B S hS).obj T)) :
    DCAG.AlgebraicSpace.DplusCoh (representedSpace T)
        ((representedDualityQuasicoherentDerivedEquivalence B S hS T).functor.obj M).obj ↔
      DerivedCategoryB.derivedCategoryBPlus
        (fun N : ((BigFppfOver.toScheme B S hS).obj T).Modules ↦ _root_.SheafOfModules.IsCoherent N)
        M.obj := by
  have hc : ∀ n : ℤ, AlgebraicSpace.coh (representedSpace T)
    ((@DerivedCategory.homologyFunctor _ _ _
      (HasDerivedCategory.standard _) n).obj
        ((representedDualityQuasicoherentDerivedEquivalence B S hS T).functor.obj M).obj) ↔
      _root_.SheafOfModules.IsCoherent
        ((DerivedCategory.homologyFunctor ((BigFppfOver.toScheme B S hS).obj T).Modules n).obj
          M.obj) := fun n ↦
    ⟨fun h ↦ (coh_representedZariskiPullback_iff T _ (M.property n)).1
        (coh_of_iso (representedDualityHomologyIso T M n) h),
      fun h ↦ coh_of_iso (representedDualityHomologyIso T M n).symm
        ((coh_representedZariskiPullback_iff T _ (M.property n)).2 h)⟩
  exact and_congr (exists_congr fun n₀ ↦ forall_congr' fun n ↦ forall_congr' fun _ ↦
    isZero_homology_representedDuality_iff T M n)
    (forall_congr' hc)

/-- **`p^×` preserves `D^+_coh` for a proper morphism of represented spaces** (a step of GL26
`lem:upper_shriek_coherent_cohomology`): for `g : T' ⟶ T` whose underlying morphism of schemes
`g₀` is proper between Noetherian schemes, the right adjoint of `R(h_g)_*` on `D_qc`
maps `D^+_coh(h_T)` into `D^+_coh(h_{T'})`.  It corresponds to the scheme-level `g₀^×` under the
comparison equivalences ([Stacks, Tag 0E6E]), which preserves `D^+_Coh`, and `D^+_coh`
corresponds to `D^+_Coh` (`dplusCoh_representedDuality_iff`). -/
theorem dplusCoh_representedRightAdjoint
    {T' T : BigFppfOver B S hS}
    (g : T' ⟶ T) [IsNoetherian ((BigFppfOver.toScheme B S hS).obj T')]
    [IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    [IsProper ((BigFppfOver.toScheme B S hS).map g)]
    (hXqc : IsQuasiCompactSpace B S hS (yoneda.obj T'))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS (yoneda.obj T'))
    (hYqc : IsQuasiCompactSpace B S hS (yoneda.obj T))
    (hYqs : IsAbsolutelyQuasiSeparated B S hS (yoneda.obj T))
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS (representedSpace T).1
      (representedSpace T).2)
    (hE : DCAG.AlgebraicSpace.DplusCoh (representedSpace T) E.obj) :
    haveI := isLeftAdjoint_quasicoherentDerivedPushforward
      (representedSpaceMap B S hS g)
      hXqc hXqs hYqs
    DCAG.AlgebraicSpace.DplusCoh (representedSpace T')
      ((quasicoherentDerivedPushforward B S hS (representedSpaceMap B S hS g)
          (representedSpaceMap_isQuasiCompact g hXqc hYqs)
          (representedSpaceMap_isQuasiSeparated g hXqs)).rightAdjoint.obj
            E).obj := by
  let eqT := representedDualityQuasicoherentDerivedEquivalence B S hS T
  let eqT' := representedDualityQuasicoherentDerivedEquivalence B S hS T'
  let M := eqT.inverse.obj E
  have hM : DerivedCategoryB.derivedCategoryBPlus
      (fun N : ((BigFppfOver.toScheme B S hS).obj T).Modules ↦ _root_.SheafOfModules.IsCoherent N)
      M.obj :=
    (dplusCoh_representedDuality_iff T M).1 (DCAG.Reflexivity.dplusCoh_of_iso
      ((ObjectProperty.ι _).mapIso (eqT.counitIso.app E)).symm hE)
  have ha := derivedCategoryBPlus_twistedInverseImage_of_isProper
    ((BigFppfOver.toScheme B S hS).map g) M hM
  have h1 := (dplusCoh_representedDuality_iff T' _).2 ha
  have := isLeftAdjoint_quasicoherentDerivedPushforward
    (representedSpaceMap B S hS g)
    hXqc hXqs hYqs
  let R := (quasicoherentDerivedPushforward B S hS (representedSpaceMap B S hS g)
    (representedSpaceMap_isQuasiCompact g hXqc hYqs)
    (representedSpaceMap_isQuasiSeparated g hXqs)).rightAdjoint
  let e :=
    (representedRightAdjointIso g hXqc hXqs hYqc hYqs).app M ≪≫ R.mapIso
      (eqT.counitIso.app E)
  exact DCAG.Reflexivity.dplusCoh_of_iso ((ObjectProperty.ι _).mapIso e) h1

end Transfer

end DCAG.Duality
