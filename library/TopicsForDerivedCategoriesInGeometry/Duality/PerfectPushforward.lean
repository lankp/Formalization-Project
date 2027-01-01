/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.CohomologyBaseChangeChartReduction
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.PseudoCoherentMorphism
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectProperPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedModulePushforwardTotalRightDerived
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyAndBaseChangeVanishing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.BoundedCoherentTriangulated
public import TopicsForDerivedCategoriesInGeometry.Duality.FiniteTorDimension
public import TopicsForDerivedCategoriesInGeometry.Duality.FlatBaseChangeOfPerfPull
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locus.TorAmplitudeAffine

/-!
# Direct images of perfect complexes and flat base change for the right adjoint

Let `g : X ⟶ Z` be a pseudo-coherent morphism of finite Tor-dimension of quasi-compact
quasi-separated algebraic spaces and `C ∈ D(𝒪_X)` perfect.  If `Rg_*C` is pseudo-coherent, then it
is perfect.  With flat base change for the right adjoint `g^×` of `Rg_*` along `v` it follows that
the map `Lu^*g^× ⟶ f^×Lv^*` is an isomorphism if `g` is pseudo-coherent and quasi-proper and the
base change `f` of `g` has finite Tor-dimension.

## Main results

* `isPerfect_push_of_isPseudoCoherent`: the direct image of a perfect complex along a
  pseudo-coherent morphism of finite Tor-dimension is perfect if it is pseudo-coherent ([Nee23,
  Corollary 5.18 (i)]).
* `isIso_upperTimesBaseChange_app_of_isPseudoCoherent`: the base change map of `g^×` along a flat
  morphism is an isomorphism, for `g` pseudo-coherent and quasi-proper and `f` of finite
  Tor-dimension ([Nee23, Lemma 5.20 (i)]).

## References

* [Nee23], Section 5.

## Tags

perfect complex, pseudo-coherent, finite Tor-dimension, Grothendieck duality, base change
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An object of `D(R)` of finite Tor-dimension is represented by a bounded complex of flat
modules. -/
theorem exists_flatRepresentative_of_hasFiniteTorDimensionCanonical {R : Type u} [CommRing R]
    (K : DerivedCategory (ModuleCat.{u} R))
    (h : DCAG.TorAmplitude.HasFiniteTorDimensionCanonical R K) :
    ∃ a b, DCAG.TorAmplitude.HasFlatRepresentative K a b := by
  obtain ⟨a, b, hab⟩ :=
    (DCAG.TorAmplitude.hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical
      R K).1 h
  exact ⟨a, b, (DCAG.TorAmplitude.hasTorAmplitudeCanonical_iff_hasFlatRepresentative
    _ K a b).1 hab⟩

/-- **Direct images of perfect complexes over an affine base**: for a perfect morphism `g` from a
quasi-compact quasi-separated algebraic space to an affine scheme and `C` perfect, `Rg_*C` is
perfect if it is pseudo-coherent. -/
theorem isPerfect_push_of_isPseudoCoherent_of_isAffine (U : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] {X : AlgebraicSpaces B S hS}
    (g : X ⟶ (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS))
    (hg : Space.IsPerfect B S hS g.hom) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (C : D B S hS X)
    (hC : AlgebraicSpace.Perf X C)
    (hgC : AlgebraicSpace.IsPseudoCoherent _ ((push g).obj C)) :
    AlgebraicSpace.Perf _ ((push g).obj C) := by
  have hg' := isQcqsHom_of_qcqs g hXqc hXqs
    (isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS U inferInstance)
  have hgq : AlgebraicSpace.Dqc _ ((push g).obj C) :=
    ((pushQc g hg'.qc hg'.qs).obj ⟨C, qcohDerived_of_isPerfect B S hS X C hC⟩).property
  have hTor := hasFiniteTorDimensionCanonical_representedAffineDerivedSections_of_isPerfect B S hS
    U g hg hXqc hXqs C hC
  rw [totalRightDerived_modulePushforward_eq] at hTor
  have hpc := Perfectness.isPseudoCoherent_sections B S hS (U := U) (E := (push g).obj C) hgq hgC
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS U _ hgq
  exact RingedSite.IsPerfect.of_iso _ (isPerfect_representedAffineDerivedAssociated_obj B S hS U _
    ((DCAG.Perfect.isPerfect_iff_pseudoCoherent_and_finiteTorDimension _).1.2
      ⟨hpc, exists_flatRepresentative_of_hasFiniteTorDimensionCanonical _ hTor⟩))
        (asIso ((representedAffineDerivedAdjunction B S hS U).counit.app _))

/-- Let `g : X ⟶ Z` be a perfect morphism of algebraic spaces, `X` and `Z` quasi-compact and
quasi-separated, and `C ∈ D(𝒪_X)` perfect.  If `Rg_*C` is pseudo-coherent, then it is perfect. -/
theorem isPerfect_push_of_isPseudoCoherent_of_isPerfect {X Z : AlgebraicSpaces B S hS} (g : X ⟶ Z)
    (hg : IsQcqsHom g) (hgp : Space.IsPerfect B S hS g.hom) (C : D B S hS X)
    (hC : AlgebraicSpace.Perf X C) (hgC : AlgebraicSpace.IsPseudoCoherent Z ((push g).obj C)) :
    AlgebraicSpace.Perf Z ((push g).obj C) := by
  have hCq := qcohDerived_of_isPerfect B S hS X C hC
  refine isPerfect_of_forall_isAffineChart_smallEtaleDerivedModulePullback _ fun V hV ↦ ?_
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Z.1).obj V)) := hV
  let t := chartToSpace B S hS Z V
  have htf : IsFlat B S hS t.hom := isFlat_of_isEtale B S hS (isEtale_chartToSpace B S hS Z V)
  have sq := IsPullback.of_hasPullback g t
  have hVqc : IsQuasiCompactSpace B S hS (chartSpace B S hS Z V).1 :=
    isQuasiCompactSpace_yoneda_of_isAffine B S hS _ hV
  have hVqs : IsQuasiSeparatedSpace (chartSpace B S hS Z V) :=
    isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS _ hV
  have hg' := isQcqsHom_of_isPullback sq hg hVqc hVqs
  have := isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS g t _ _ sq hg.qc hg.qs
    (torIndependent_of_isFlat g htf) C hCq
  let e := asIso (smallEtaleDerivedModuleBaseChangeMap B S hS g t _ _ sq.w C)
  have hC' := isPerfect_smallEtaleDerivedModulePullback (pullback.fst g t) C hC
  refine RingedSite.IsPerfect.of_iso _ (isPerfect_push_of_isPseudoCoherent_of_isAffine
    ((SmallEtale.toOver B S hS Z.1).obj V) (pullback.snd g t)
    (isPerfect_of_isPullback_of_isFlat B S hS sq htf hgp) hg'.srcQc hg'.srcQs _ hC'
      ?_) e.symm
  exact (RingedSite.isPseudoCoherentObject _).prop_of_iso e
    (isPseudoCoherent_smallEtaleDerivedModulePullback t _ hgC)

/-- **Corollary 5.18** (i): let `g : X ⟶ Z` be a pseudo-coherent morphism of finite Tor-dimension of
quasi-compact quasi-separated algebraic spaces and `C ∈ D(𝒪_X)` perfect.  If `Rg_*C` is
pseudo-coherent, then it is perfect.

Source statement: Let `g : X ⟶ Z` be a concentrated, pseudo-coherent morphism of quasi-separated,
quasi-compact stacks, and suppose `g` is of finite Tor-dimension. (i) If `C ∈ D_qc(X)` is perfect
and `g_*C ∈ D_qc(Z)` is pseudo-coherent, then `g_*C` is perfect.

A pseudo-coherent morphism of finite Tor-dimension is perfect (Stacks 0687), and over an affine base
the derived sections of `Rg_*C` have finite Tor-dimension by AxiomMath's
`preservesFiniteTorDimensionSections_of_isPerfect` (Stacks 08EV).

The source asks that `g` have finite Tor-dimension at every point.  Here the bound is asked on each
affine étale chart.  For a pseudo-coherent morphism, as here, the two agree by
[Nee23, Corollary 5.15]. -/
@[paper Nee23 "5.18" "(i), algebraic spaces"]
theorem isPerfect_push_of_isPseudoCoherent {X Z : AlgebraicSpaces B S hS} (g : X ⟶ Z)
    (hg : IsQcqsHom g) (hgpc : Space.IsPseudoCoherent B S hS g.hom)
    (hgtor : HasFiniteTorDimension g) (C : D B S hS X)
    (hC : AlgebraicSpace.Perf X C) (hgC : AlgebraicSpace.IsPseudoCoherent Z ((push g).obj C)) :
    AlgebraicSpace.Perf Z ((push g).obj C) :=
  isPerfect_push_of_isPseudoCoherent_of_isPerfect g hg
    (isPerfect_of_isPseudoCoherent_of_hasFiniteTorDimension g hgpc hgtor) C hC hgC

/-- **Lemma 5.20** (i): let `W = X ×_Z Y` be a cartesian square of quasi-compact quasi-separated
algebraic spaces, with projections `u : W ⟶ X` and `f : W ⟶ Y`, in which `v : Y ⟶ Z` is flat,
`g : X ⟶ Z` is pseudo-coherent and `f` has finite Tor-dimension.  Suppose that `Rg_*` takes perfect
complexes to pseudo-coherent ones, as it does for `g` quasi-proper.  Then the base change map
`Lu^*g^×E ⟶ f^×Lv^*E` is an isomorphism for every `E ∈ D_qc(Z)`.

Source statement: As in Notation 5.8 suppose we are given a 2-cartesian square of quasi-compact,
quasi-separated stacks. Assume that `D_qc(X)` and `D_qc(Z)` are compactly generated, that `Z` has
quasi-affine diagonal, that `v` is flat and that `g` is quasi-proper and concentrated. Assume
further that (i) the stack `Z` satisfies Thomason's condition, the map `g` is pseudo-coherent, and
the map `f` has finite Tor-dimension. Then the base-change map `Φ : u^*g^×E ⟶ f^×v^*E` is an
isomorphism.

The statement is for algebraic spaces.  For a quasi-compact quasi-separated one `D_qc` is compactly
generated and Thomason's condition holds, and every quasi-compact quasi-separated morphism is
concentrated.  Quasi-properness of `g` is the hypothesis `hgq`, for perfect complexes only.

The source asks that `f` have finite Tor-dimension at every point.  Here the bound is asked on each
affine étale chart.  For a pseudo-coherent morphism, as here, the two agree by
[Nee23, Corollary 5.15]. -/
@[paper Nee23 "5.20" "(i), algebraic spaces"]
theorem isIso_upperTimesBaseChange_app_of_isPseudoCoherent {W X Y Z : AlgebraicSpaces B S hS}
    {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z} (sq : IsPullback u f g v)
    (hg : IsQcqsHom g) (hZqc : IsQuasiCompactSpace B S hS Z.1)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hvf : IsFlat B S hS v.hom) (hgpc : Space.IsPseudoCoherent B S hS g.hom)
    (hgq : ∀ C : D B S hS X, AlgebraicSpace.Perf X C → AlgebraicSpace.IsPseudoCoherent Z
      ((push g).obj C))
    (hf : HasFiniteTorDimension f) (E : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsIso ((upperTimesBaseChange sq hg hYqc hYqs hvf).app E) := by
  have hC (C : (AlgebraicSpace.Dqc X).FullSubcategory)
    (h : IsCompactObject.{u} C) : AlgebraicSpace.Perf X C.obj :=
    (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hg.srcQc hg.srcQs C).1 h
  refine isIso_upperTimesBaseChange_app_of_perf_pull_push sq hg hZqc hYqc hYqs hvf
    (fun C h ↦ hgq _ (hC C h)) (fun C h ↦ ?_) E
  have := isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS g v _ _ sq hg.qc hg.qs
    (torIndependent_of_isFlat g hvf) C.obj C.property
  let e := asIso (smallEtaleDerivedModuleBaseChangeMap B S hS g v _ _ sq.w C.obj)
  refine RingedSite.IsPerfect.of_iso _ (isPerfect_push_of_isPseudoCoherent f
    (isQcqsHom_of_isPullback sq hg hYqc hYqs)
    (isPseudoCoherent_of_isPullback_of_isFlat B S hS sq hvf hgpc) hf _
    (isPerfect_smallEtaleDerivedModulePullback u C.obj (hC C h)) ?_) e.symm
  exact (RingedSite.isPseudoCoherentObject _).prop_of_iso e
    (isPseudoCoherent_smallEtaleDerivedModulePullback v _ (hgq _ (hC C h)))

end DCAG.Duality
