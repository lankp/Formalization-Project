/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Perfectness.ClosedPoints
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedPushforwardPullbackTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.GenericFibreResidueFieldSquare

/-!
# The points at which a bounded coherent complex is perfect form an open set

Guisado Villalgordo–Lank (GL26), **Lemma 6.7** (`lem:perfect_locus_open`): for a Noetherian
algebraic space `X` and `E ∈ D^b_coh(X)`, the set of points `p ∈ |X|` with `Ls^*E` perfect, `s` a
representative of `p`, is open (`isOpen_setOf_exists_represents_perf_pull`; independent of the
representative,
`perfectLocus_eq_forall`; non-vacuity
`FourierMukai.Examples.isOpen_setOf_exists_represents_perf_pull_nonVacuity`).

## Main results

* `isBounded_of_perf`: A perfect object on a quasi-compact algebraic space is cohomologically
  bounded (`P ≅ P ⊗^L 𝒪` and `P ⊗^L -` moves the bounds by constants).
* `tautological_hom`: The tautological point `𝟙 : Spec k ⟶ Spec k` of the space of a representative
  is the identity.
* `perf_iff_dbqc_of_representative`: at a representative `x : Spec k ⟶ X`, a pseudo-coherent object
  of `D(Spec k)` is perfect if and only if it lies in `D^b_qc`.
* `exists_basicOpen_isBounded`: Openness on an affine chart (Stacks 0BYP).
* `isOpen_setOf_exists_represents_perf_pull`: Lemma 6.7 (`lem:perfect_locus_open`).
* `perfectLocus_eq_forall`: In Lemma 6.7 "for a representative" may be read as "for every
  representative": for `E` pseudo-coherent, `Ls^*E` is perfect for some representative `s` of `p` if
  and only if it is for every one.

## Implementation notes

### Proof

* Over a field point, perfect is bounded (`perf_iff_dbqc_of_representative`: perfect objects are
  bounded on a quasi-compact space, `isBounded_of_perf`; conversely Proposition 3.12, (4) ⟹ (1),
  on `Spec k`, whose single point is represented by the identity, with Lemma 3.8).
* At `p`, an affine étale chart `U = Spec R` with a point `z` over `p`; `K = RΓ(U, u^*E)` is
  pseudo-coherent and bounded below, and its derived fibre at `z` is bounded (Lemma 3.8 and the
  fibre comparison `Perfectness.isZero_homology_pull_chartRepresentative_iff`).  Stacks 0BYP
  (AxiomMath's `exists_away_bounded_free_complex_representing_of_fibre_vanishing_below`) gives `f ∉
  𝔮_z` with `K_f` perfect, so every fibre over `D(f)` is bounded (`exists_basicOpen_isBounded`).
* The image of `D(f)` in `|X|` is open (Stacks 03IR, AxiomMath's `isOpenMap_pointsMap_of_isEtale`)
  and lies in the locus.

## References

* [GL26] Lemma 6.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03IR, 0BYP.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.Perfectness

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Perfect objects are bounded -/

/-- A perfect object on a quasi-compact algebraic space is cohomologically bounded
(`P ≅ P ⊗^L 𝒪` and `P ⊗^L -` moves the bounds by constants:
`AlgebraicGeometry.Space.exists_isGE_smallEtaleDerivedTensor_of_isPerfect`,
`AlgebraicGeometry.Space.exists_isLE_smallEtaleDerivedTensor_of_isPerfect_of_isLE`). -/
theorem isBounded_of_perf {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    {P : D B S hS X} (hP : AlgebraicSpace.Perf X P) : DerivedCategoryB.IsBounded P := by
  have h0ge : (structureDerived X).IsGE 0 :=
    inferInstanceAs (((DerivedCategory.singleFunctor _ 0).obj _).IsGE 0)
  have h0le : (structureDerived X).IsLE 0 :=
    inferInstanceAs (((DerivedCategory.singleFunctor _ 0).obj _).IsLE 0)
  have e := ((smallEtaleDerivedTensorProduct B S hS X).unitIso P).symm
  obtain ⟨c, hc⟩ := AlgebraicGeometry.Space.exists_isGE_smallEtaleDerivedTensor_of_isPerfect hXqc P
    hP
  obtain ⟨m, hm⟩ := AlgebraicGeometry.Space.exists_isLE_smallEtaleDerivedTensor_of_isPerfect_of_isLE
    hXqc P hP (structureDerived X) 0 h0le
  have hge := hc (structureDerived X) 0 h0ge
  exact ⟨⟨0 + c, fun i hi ↦ (DerivedCategory.isZero_of_isGE _ (0 + c) i hi (hX := hge)).of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso e)⟩,
    ⟨m, fun i hi ↦ (DerivedCategory.isZero_of_isLE _ m i hi (hX := hm)).of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso e)⟩⟩

/-! ### Perfectness at a field-valued point -/

/-- The tautological point `𝟙 : Spec k ⟶ Spec k` of the space of a representative is the
identity. -/
theorem tautological_hom {X : AlgebraicSpaces B S hS} (x : Representative X) :
    (AlgebraicSpace.tautological hS x.contained x.toBase).hom = 𝟙 x.space :=
  ObjectProperty.hom_ext _ (by
    change yonedaEquiv.symm (𝟙 _) = 𝟙 _
    ext T f
    exact Category.comp_id f)

/-- **Over a field, perfect is bounded.**  For a representative `x : Spec k ⟶ X` and a
pseudo-coherent `F ∈ D(𝒪_{Spec k})`, `F` is perfect iff `F ∈ D^b_qc(Spec k)` (Proposition 3.12,
(1) ⇔ (4), on `Spec k`, whose only point is represented by the identity, Lemma 3.8). -/
theorem perf_iff_dbqc_of_representative
    {X : AlgebraicSpaces B S hS} (x : Representative X) {F : D B S hS x.space}
    (hpc : AlgebraicSpace.IsPseudoCoherent x.space F) : AlgebraicSpace.Perf x.space F ↔
      Dbqc x.space F := by
  obtain ⟨hqc, hqs, -, -⟩ := AlgebraicSpace.nonVacuity_affine_univ
    (x.siteObject B S hS X.1) (isAffine_toScheme_obj_siteObject B S hS x)
  refine ⟨fun h ↦ ⟨isBounded_of_perf hqc h,
    AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB x.space F h⟩, fun hF ↦ ?_⟩
  refine perf_of_fibreBounded hqc hF hpc fun y ↦ ?_
  let t := AlgebraicSpace.tautological hS x.contained x.toBase
  have ht : DbCoh t.space ((pull t.hom).obj F) := by
    let eF : (pull t.hom).obj F ≅ F :=
      eqToIso (congrArg (fun f ↦ (pull f).obj F) (tautological_hom x)) ≪≫
        ((BaseChange.pullPushData B S hS).pullId x.space).app F
    exact ⟨⟨DerivedCategoryB.isBounded_of_iso eF.symm hF.1,
      AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS t.hom F
        hF.2⟩,
      AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback t.hom F hpc⟩
  exact ((exists_dbCoh_pull_iff_forall_dbCoh_pull t.point F hpc).1 ⟨t, rfl, ht⟩ y
    (AlgebraicSpace.pts_fieldSpace_eq hS x.contained x.toBase y.point)).1

/-! ### The bounded locus on an affine chart is open (Stacks 0BYP) -/

section Chart

open CochainComplex.DerivedExtensionScalars

variable {X : AlgebraicSpaces B S hS} (U : SmallEtale B S hS X.1) [IsAffine (chartScheme U)]

/-- If the localization `K_f` of the derived sections `K = RΓ(U, u^*E)` is perfect, then the derived
fibre of `E` at the residue field point of every `z'` with `f(z') ≠ 0` is bounded:
`K ⊗ᴸ κ(z') = K_f ⊗ᴸ κ(z')` is perfect. -/
private theorem isBounded_pull_chartRepresentative_of_isPerfect_away (E : D B S hS X)
    (hEq : AlgebraicSpace.Dqc X E) (f : Γ(chartScheme U, ⊤))
    (hperf : StacksDraft.Perfect.IsPerfect ((totalDerivedExtensionScalars.{u, u, u}
      (algebraMap Γ(chartScheme U, ⊤) (Localization.Away f))).functor.obj
        (AlgebraicSpace.chartSections U E)))
    (z' : chartScheme U) (hz' : f ∉ AlgebraicSpace.chartPrime U z') :
    DerivedCategoryB.IsBounded ((pull (chartRepresentative U z').hom).obj E) := by
  let K := AlgebraicSpace.chartSections U E
  let κ := chartResidueField U z'
  have hu : IsUnit (algebraMap Γ(chartScheme U, ⊤) κ f) :=
    isUnit_iff_ne_zero.2 fun h0 ↦ hz' (Ideal.algebraMap_residueField_eq_zero.1 h0)
  let l : Localization.Away f →+* κ := IsLocalization.Away.lift f hu
  have hl : l.comp (algebraMap Γ(chartScheme U, ⊤) (Localization.Away f)) =
      algebraMap Γ(chartScheme U, ⊤) κ := IsLocalization.Away.lift_comp f hu
  have hperf' := StacksDraft.Perfect.isPerfect_derivedExtensionScalars.{u, u, u} l _ hperf
  let e : (totalDerivedExtensionScalars.{u, u, u} l).functor.obj
        ((totalDerivedExtensionScalars.{u, u, u}
          (algebraMap Γ(chartScheme U, ⊤) (Localization.Away f))).functor.obj K) ≅
      (totalDerivedExtensionScalars.{u, u, u} (algebraMap Γ(chartScheme U, ⊤) κ)).functor.obj K :=
    (totalDerivedExtensionScalarsComp.{u, u} _ l).app K ≪≫
      (eqToIso (congrArg (fun φ ↦ (totalDerivedExtensionScalars.{u, u, u} φ).functor) hl)).app K
  exact (isBounded_pull_chartRepresentative_iff U z' E hEq).2
    (DerivedCategoryB.isBounded_of_iso e (isBounded_of_isPerfect hperf'))

/-- **Openness on an affine chart** (Stacks 0BYP): let `E` be pseudo-coherent, quasi-coherent
and bounded below.  If the derived fibre of `E` at the residue field point of `z ∈ U` is bounded,
there is `f ∈ Γ(U, 𝒪)` not vanishing at `z` such that the derived fibre at the residue field
point of every `z'` with `f(z') ≠ 0` is bounded.  On rings:
`K = RΓ(U, u^*E)` is pseudo-coherent and bounded below, AxiomMath's
`exists_away_bounded_free_complex_representing_of_fibre_vanishing_below` gives `f` with `K_f`
perfect, and `K ⊗ᴸ κ(z') = K_f ⊗ᴸ κ(z')` is then perfect, hence bounded. -/
theorem exists_basicOpen_isBounded (E : D B S hS X) (hEq : AlgebraicSpace.Dqc X E)
    (hpc : AlgebraicSpace.IsPseudoCoherent X E) (hb : DerivedCategoryB.IsBoundedBelow E)
    (z : chartScheme U)
    (hz : DerivedCategoryB.IsBounded ((pull (chartRepresentative U z).hom).obj E)) :
    ∃ f : Γ(chartScheme U, ⊤), f ∉ AlgebraicSpace.chartPrime U z ∧ ∀ z' : chartScheme U,
      f ∉ AlgebraicSpace.chartPrime U z' →
      DerivedCategoryB.IsBounded ((pull (chartRepresentative U z').hom).obj E) := by
  let K := AlgebraicSpace.chartSections U E
  have hKpc := isPseudoCoherent_chartSections U E hEq hpc
  obtain ⟨c, hc⟩ := hb
  have hKge : ∃ c : ℤ, K.IsGE c := ⟨c, (DerivedCategory.isGE_iff K c).2 fun i hi ↦
    isZero_homology_chartSections U E hEq i (hc i hi)⟩
  obtain ⟨a, ha⟩ := hz.1
  have hbelow : ∀ i : ℤ, i < a → IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} (chartResidueField U z)) i).obj
        ((totalDerivedExtensionScalars.{u, u, u}
          (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z))).functor.obj K)) :=
    fun i hi ↦ (isZero_homology_pull_chartRepresentative_iff U z E hEq i).1 (ha i hi)
  obtain ⟨f, hf, hperf, -⟩ :=
    StacksDraft.Perfect.exists_away_bounded_free_complex_representing_of_fibre_vanishing_below.{u,
        u}
      (AlgebraicSpace.chartPrime U z) K hKpc hKge a hbelow
  exact ⟨f, hf, isBounded_pull_chartRepresentative_of_isPerfect_away U E hEq f hperf⟩

end Chart

/-! ### Lemma 6.7 -/

section Main

open ZeroObject

attribute [local instance] pointTopology

/-- For an affine étale chart `U` of `X` and `f ∈ Γ(U, 𝒪)`, the image of `D(f)` in `|X|` is open
(étale morphisms are open on points, Stacks 03IR). -/
private theorem isOpen_image_pointsMap_basicOpen {X : AlgebraicSpaces B S hS}
    (U : SmallEtale B S hS X.1) [IsAffine (chartScheme U)] (f : Γ(chartScheme U, ⊤)) :
    IsOpen (pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.obj.hom ''
      ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)).symm ''
        {w : chartScheme U | f ∉ AlgebraicSpace.chartPrime U w})) := by
  let T := (SmallEtale.toOver B S hS X.1).obj U
  refine isOpenMap_pointsMap_of_isEtale B S hS U.obj.hom (isAlgebraicSpace_yoneda B S hS T) X.2
    (isEtale_representedChartToSpace X U) _ ?_
  exact (schemePointsHomeomorph B S hS T).symm.isOpenMap _ (isOpen_setOf_notMem_chartPrime U f)

/-- **Lemma 6.7** (`lem:perfect_locus_open`), as stated: for a Noetherian algebraic space `X` and
`E ∈ D^b_coh(X)`, the set of points `p ∈ |X|` such that `Ls^*E` is perfect for a representative
`s : Spec k ⟶ X` of `p` is open in `|X|` (by `perfectLocus_eq_forall`, "a" may be read as "every").

Proof: at `p`, an affine étale chart `U` with a point `z` over `p`
(`AlgebraicSpace.exists_chart_at`); the derived fibre at the residue field point of `z` is perfect
(Lemma 3.8), and Stacks 0BYP on the chart (`exists_basicOpen_isBounded`) gives an open
`D(f) ∋ z` of `U` on which every derived fibre is perfect; its image in `|X|` is open (étale
morphisms are open on points, AxiomMath's `isOpenMap_pointsMap_of_isEtale`, Stacks 03IR).  Over
a field, perfect is bounded (`perf_iff_dbqc_of_representative`).

The Noetherian hypothesis `_hN` is that of the printed statement; the proof uses only that `E` is
quasi-coherent, pseudo-coherent and bounded below.

Source statement: Let $X$ be a Noetherian algebraic space. For any $E\in
D^b_{\operatorname{coh}}(X)$, the collection of $p\in |X|$ such that $\mathbf{L}s^\ast E$ is
perfect, where $s\colon \operatorname{Spec}(k)\to X$ is a representative of $p$, is open in $|X|$.
-/
@[paper GL26 "lem:perfect_locus_open"]
theorem isOpen_setOf_exists_represents_perf_pull {X :
    AlgebraicSpaces B S hS}
    (_hN : IsNoetherianSpace X) {E : D B S hS X} (hE : DbCoh X E) :
    IsOpen {p : Pts X | ∃ s : Representative X, s.Represents p ∧
      AlgebraicSpace.Perf s.space ((pull s.hom).obj E)} := by
  obtain ⟨hEb, hpc⟩ := hE
  have hEq : AlgebraicSpace.Dqc X E := hEb.2
  have hDb : ∀ s : Representative X, AlgebraicSpace.Perf s.space ((pull s.hom).obj E) ↔
      DerivedCategoryB.IsBounded ((pull s.hom).obj E) := fun s ↦
    (perf_iff_dbqc_of_representative s
      (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback s.hom E hpc)).trans
      ⟨fun h ↦ h.1, fun h ↦ ⟨h,
        AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS s.hom E
        hEq⟩⟩
  have hdb := fun s : Representative X ↦ dbCoh_pull_iff_isBounded
    s E hpc
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨s, hsp, hs⟩
  obtain ⟨U, hU, z, hz⟩ := exists_chart_at X p
  have hxz : DerivedCategoryB.IsBounded ((pull (chartRepresentative U z).hom).obj E) :=
    (hdb _).1 ((exists_dbCoh_pull_iff_forall_dbCoh_pull p E hpc).1 ⟨s, hsp, (hdb s).2
        ((hDb s).1 hs)⟩ _ (by
      rw [← hz]
      exact chartRepresentative_represents U z))
  obtain ⟨f, hf, hfz⟩ := exists_basicOpen_isBounded U E hEq hpc hEb.1.1 z hxz
  refine ⟨_, ?_, isOpen_image_pointsMap_basicOpen U f, ⟨_, ⟨z, hf, rfl⟩, hz⟩⟩
  rintro _ ⟨_, ⟨z', hz', rfl⟩, rfl⟩
  exact ⟨chartRepresentative U z', chartRepresentative_represents U z', (hDb _).2 (hfz z' hz')⟩

/-- In Lemma 6.7 "for a representative" may be read as "for every representative": for `E`
pseudo-coherent, `Ls^*E` is perfect for some representative `s` of `p` iff for every one
(Lemma 3.8 and `perf_iff_dbqc_of_representative`). -/
theorem perfectLocus_eq_forall {X : AlgebraicSpaces B S hS}
    {E : D B S hS X} (hpc : AlgebraicSpace.IsPseudoCoherent X E) :
    {p : Pts X | ∃ s : Representative X, s.Represents p ∧
      AlgebraicSpace.Perf s.space ((pull s.hom).obj E)} =
    {p : Pts X | ∀ s : Representative X, s.Represents p →
      AlgebraicSpace.Perf s.space ((pull s.hom).obj E)} := by
  have hD : ∀ s : Representative X, AlgebraicSpace.Perf s.space ((pull s.hom).obj E) ↔
      DbCoh s.space ((pull s.hom).obj E) := fun s ↦
    (perf_iff_dbqc_of_representative s
      (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback s.hom E hpc)).trans
      ⟨fun h ↦ ⟨h,
        AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback s.hom E hpc⟩,
      fun h ↦ h.1⟩
  ext p
  simp only [Set.mem_ofPred_eq, hD]
  exact exists_dbCoh_pull_iff_forall_dbCoh_pull p E hpc

end Main

end FourierMukai.Perfectness
