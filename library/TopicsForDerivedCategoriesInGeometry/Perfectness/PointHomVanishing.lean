/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.PullPush.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import Preliminaries.MoreOnAlgebra.Perfect.ResidueFieldHom
public import TopicsForDerivedCategoriesInGeometry.Perfectness.AffineRingMaps
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locus.TorAmplitudeAffine
public import TopicsForDerivedCategoriesInGeometry.Perfectness.PointHomPull

/-!
# Perfectness detected by `𝐑ℋom(E, Ri_*𝒪)` at the points

Let `X` be a quasi-compact quasi-separated algebraic space and `E ∈ D^b_{qc}(X)` pseudo-coherent.
If `𝐑ℋom(E, Ri_*𝒪_{Spec k}) ∈ D^b_{qc}(X)` for every representative `i : Spec k ⟶ X` of every
point, then `E` is perfect ([GL26, Lemma 3.6]).

## Main results

* `exists_subsingleton_hom_shift_of_dbqc_sheafHomObj`: if `𝐑ℋom(E, G)` is bounded, then
  `Hom(E, G[m]) = 0` for `m ≫ 0`.
* `perf_of_homPointBounded_of_isAffine`: the case of an affine scheme
  ([AJS23, Theorem 2.3], (vi) ⇒ (i)).
* `perf_of_homPointBounded`: the general case.
* `perf_of_homBounded`: `E` is perfect if `𝐑ℋom(E, -)` preserves `D^b_{qc}(X)`
  ([GL26, Proposition 3.12]).

## Implementation notes

Let `s : U ⟶ X` be an étale presentation from an affine scheme.  By
`Perfectness.homPointBounded_pull_of_isEtale` the hypothesis passes to `Ls^*E`, which is therefore
perfect by the affine case, and perfectness is étale local (`perf_of_perf_pull_of_etale_surjective`,
[GL26, Lemma 3.5]).

For the affine case let `U = Spec R`, and let `i` be the point given by a prime `𝔭` of `R`.  As
`𝐑ℋom(E, Ri_*𝒪)` is bounded, `Hom(E, Ri_*𝒪[m]) = 0` for `m ≫ 0`.  On derived sections, this says
that `Hom(RΓ(E), κ(𝔭)[m]) = 0` for `m ≫ 0`, and
`DCAG.Perfect.isPerfect_of_forall_subsingleton_hom_residueField` shows that `RΓ(E)` is
perfect.

## References

* [GL26], Lemmas 3.5 and 3.6, Proposition 3.12.
* [AJS23], Theorem 2.3.

## Tags

perfect complex, pseudo-coherent, internal Hom, algebraic spaces
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.Perfectness

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `X` be a quasi-compact quasi-separated algebraic space and let `E` and `G` be objects of
`D(𝒪_X)` such that `𝐑ℋom(E, G)` is in `D^b_{qc}(X)`.  Then `Hom(E, G[m]) = 0` for `m ≫ 0`. -/
theorem exists_subsingleton_hom_shift_of_dbqc_sheafHomObj
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) {E G : D B S hS X}
    (h : Dbqc X (sheafHomObj E G)) :
    ∃ c : ℤ, ∀ m : ℤ, c ≤ m → Subsingleton (E ⟶ G⟦m⟧) := by
  let O := structureDerived X
  have hOq : AlgebraicSpace.Dqc X O := (IntegralTransform.structureQcObj X).property
  obtain ⟨⟨-, b, -, hb⟩, hMq⟩ := (dbqc_iff _).1 h
  have hOc : IsCompactObject.{u} (⟨O, hOq⟩ : (AlgebraicSpace.Dqc X).FullSubcategory) :=
    (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hXqc hXqs ⟨O, hOq⟩).2
      (isPerfect_unit X)
  obtain ⟨N, hN⟩ := exists_hom_eq_zero_of_isCompactObject X hXqc hXqs ⟨O, hOq⟩ hOc
  refine ⟨b + N, fun m hm ↦ ?_⟩
  -- `Hom(𝒪, 𝐑ℋom(E, G)[m]) = 0`
  have := hb
  have : ((sheafHomObj E G)⟦m⟧).IsLE (b - m) :=
    DerivedCategory.TStructure.t.isLE_shift _ b m (b - m) (by lia)
  have : ((sheafHomObj E G)⟦m⟧).IsLE (-N) :=
    DerivedCategory.TStructure.t.isLE_of_le _ (b - m) (-N) (by lia)
  have h0 : Subsingleton (O ⟶ (sheafHomObj E G)⟦m⟧) :=
    subsingleton_of_forall_eq 0 (hN _ (WeakApproximability.qcohDerived_shift X hMq m) this)
  -- `Hom(E[-m], G) ≅ Hom(𝒪[-m] ⊗ E, G) ≅ Hom(𝒪[-m], 𝐑ℋom(E, G))`
  let _ : ((tensor X).flip.obj E).CommShift ℤ :=
    (smallEtaleDerivedTensorProduct B S hS X).commShiftLeft E
  let e : tensorObj (O⟦-m⟧) E ≅ E⟦-m⟧ :=
    (((tensor X).flip.obj E).commShiftIso (-m)).app O ≪≫
      (shiftFunctor _ (-m)).mapIso (RelativelyQuasiPerfect.leftUnitIso E)
  let adj := (shiftEquiv' (D B S hS X) (-m) m (by lia)).toAdjunction
  let e' : (E ⟶ G⟦m⟧) ≃ (O ⟶ (sheafHomObj E G)⟦m⟧) :=
    (adj.homEquiv E G).symm.trans <| (e.homCongr (Iso.refl G)).symm.trans <|
      ((tensorSheafHomAdj E).homEquiv (O⟦-m⟧) G).trans (adj.homEquiv O (sheafHomObj E G))
  exact e'.subsingleton

section Affine

variable (T : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]

/-- An algebra `A` over `R` is, as an `R`-module, any ring isomorphic to it, read over `R`. -/
private theorem nonempty_iso_restrictScalars {R A V : Type u} [CommRing R] [CommRing A]
    [CommRing V] [Algebra R A] (e : A ≃+* V) {φ : R →+* V}
    (hφ : φ = e.toRingHom.comp (algebraMap R A)) :
    Nonempty (ModuleCat.of R A ≅ (ModuleCat.restrictScalars φ).obj (ModuleCat.of V V)) := by
  subst hφ
  let l : A ≃ₗ[R] (ModuleCat.restrictScalars (e.toRingHom.comp (algebraMap R A))).obj
      (ModuleCat.of V V) :=
    { e.toAddEquiv with
      map_smul' := fun r x ↦ (congrArg e (Algebra.smul_def r x)).trans (map_mul e _ _) }
  exact ⟨l.toModuleIso⟩

/-- For a prime `p` of the ring of an affine scheme `T`, the direct image of the structure sheaf
of the point of `T` given by `p` is the object of `D(𝒪_T)` associated with the residue field. -/
theorem nonempty_push_specOverPoint_structureDerived_iso
    (p : Ideal Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) [p.IsPrime] :
    Nonempty ((push (specOverPoint T (contains_spec_residueField T p)
        (algebraMap _ p.ResidueField)).hom).obj (structureDerived _) ≅
      (representedAffineDerivedAssociated B S hS T).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} _) 0).obj
          (ModuleCat.of _ p.ResidueField))) := by
  let hp := contains_spec_residueField T p
  let g := residueHom T p
  let V := specOver T hp (algebraMap _ p.ResidueField)
  obtain ⟨e⟩ := nonempty_push_moduleObj_iso g
    (ModuleCat.of _ Γ((BigFppfOver.toScheme B S hS).obj V, ⊤))
  obtain ⟨l⟩ := nonempty_iso_restrictScalars (specOverRingEquiv T hp (algebraMap _ p.ResidueField))
    (representedAffineCommRingCatHom_specOverHom T hp (algebraMap _ p.ResidueField))
  rw [specOverPoint_hom T hp (algebraMap _ p.ResidueField)]
  exact ⟨(push (representedSpaceMap B S hS g)).mapIso (moduleObjUnitIso V).symm ≪≫ e ≪≫
    (moduleObj T).mapIso l.symm ≪≫
    (((representedAffineAssociated B S hS T).mapDerivedCategorySingleFunctor 0).app _).symm⟩

/-- **Perfectness on an affine scheme is detected by `𝐑ℋom(E, Ri_*𝒪)` at the points**
([AJS23, Theorem 2.3], (vi) ⇒ (i)): on an affine scheme `T`, a pseudo-coherent `E ∈ D^b_{qc}(T)`
with `𝐑ℋom(E, Ri_*𝒪_{Spec k}) ∈ D^b_{qc}(T)` for every representative `i : Spec k ⟶ T` of every
point is perfect. -/
theorem perf_of_homPointBounded_of_isAffine
    {E : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T)} (hE : Dbqc _ E)
    (hpc : AlgebraicSpace.IsPseudoCoherent _ E) (h : HomPointBounded _ E) : AlgebraicSpace.Perf _
      E := by
  have hT := isAffineSpace_yoneda B S hS T inferInstance
  obtain ⟨⟨a, -, ha, -⟩, hEq⟩ := (dbqc_iff E).1 hE
  let Φ := representedAffineDerivedAssociated B S hS T
  let K := (representedAffineDerivedSections B S hS T).obj E
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS T E hEq
  let c : Φ.obj K ≅ E := asIso ((representedAffineDerivedAdjunction B S hS T).counit.app E)
  have hK := isPseudoCoherent_sections B S hS E hEq hpc
  refine RingedSite.IsPerfect.of_iso _ (isPerfect_representedAffineDerivedAssociated_obj B S hS T K
    (DCAG.Perfect.isPerfect_of_forall_subsingleton_hom_residueField hK
      (@isGE_representedAffineDerivedSections_obj B S hS T _ E a ha) fun p ↦ ?_)) c
  let x := specOverPoint T (contains_spec_residueField T p.asIdeal)
    (algebraMap _ p.asIdeal.ResidueField)
  obtain ⟨n, hn⟩ := exists_subsingleton_hom_shift_of_dbqc_sheafHomObj hT.isQuasiCompactSpace
    (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hT) (h x)
  obtain ⟨e⟩ := nonempty_push_specOverPoint_structureDerived_iso T p.asIdeal
  refine ⟨n, fun m hm ↦ ?_⟩
  have : Subsingleton (E ⟶ ((push x.hom).obj (structureDerived x.space))⟦m⟧) := hn m hm
  let e' : (K ⟶ ((DerivedCategory.singleFunctor (ModuleCat.{u} _) 0).obj
      (ModuleCat.of _ p.asIdeal.ResidueField))⟦m⟧) ≃
      (E ⟶ ((push x.hom).obj (structureDerived x.space))⟦m⟧) :=
    (representedAffineDerivedAssociatedFullyFaithful B S hS T).homEquiv.trans
      (c.homCongr ((Φ.commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso e.symm))
  exact e'.subsingleton

end Affine

/-- **Lemma 3.6** (`lem:61`): let `X` be a quasi-compact quasi-separated algebraic space and
`E ∈ D^b_{qc}(X)` pseudo-coherent.  If `𝐑ℋom(E, Ri_*𝒪_{Spec k}) ∈ D^b_{qc}(X)` for every
representative `i : Spec k ⟶ X` of every point (`HomPointBounded`), then `E` is perfect.  This is
the implication (9) ⇒ (1) of Proposition 3.12.

Source statement: "Let $X$ be a quasi-compact quasi-separated algebraic space. Consider
$E\in D^b_{\operatorname{qc}}(X)$ pseudocoherent. If
$\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E, \mathbf{R} i_\ast
\mathcal{O}_{\operatorname{Spec}(k)})\in D^b_{\operatorname{qc}}(X)$ for any $p\in |X|$ and for
$i\colon \operatorname{Spec}(k) \to X$ that represents $p$, then $E$ is perfect." -/
@[paper GL26 "lem:61"]
theorem perf_of_homPointBounded {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    {E : D B S hS X} (hE : Dbqc X E) (hpc : AlgebraicSpace.IsPseudoCoherent X E)
    (h : HomPointBounded X E) :
    AlgebraicSpace.Perf X E := by
  obtain ⟨T, s, hT, hs⟩ := exists_isEtalePresentation X hXqc hXqs
  have hU : IsAffineSpace B S hS (AlgebraicGeometry.yonedaSpace B S hS T).1 :=
    isAffineSpace_yoneda B S hS T hT
  exact perf_of_perf_pull_of_etale_surjective s hs.etale hs.surjective E <|
    perf_of_homPointBounded_of_isAffine T
      (RelativelyPerfect.dbqc_pull_of_isFlat s (isFlat_of_isEtale B S hS hs.etale) hE)
      (isPseudoCoherent_smallEtaleDerivedModulePullback s E hpc)
      (homPointBounded_pull_of_isEtale hXqc hXqs s hs.etale hU hpc h)

/-- **Proposition 3.12, (8) ⇒ (1)** (`prop:perfectness5` ⇒ `prop:perfectness1`):
(8) ⇒ (9) and (9) ⇒ (1) (Lemma 3.6). -/
theorem perf_of_homBounded
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) {E : D B S hS X} (hE : Dbqc X E)
    (hpc : AlgebraicSpace.IsPseudoCoherent X E) (h : HomBounded X E) : AlgebraicSpace.Perf X E :=
  perf_of_homPointBounded hXqc hXqs hE hpc
    (DCAG.Perfectness.homPointBounded_of_homBounded hXqs h)

end DCAG.Perfectness
