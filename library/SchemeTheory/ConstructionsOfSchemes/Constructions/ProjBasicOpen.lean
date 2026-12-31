/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjBasicOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.GradedAlgebra.Radical

/-!
# Standard opens of the homogeneous spectrum

Let `A = ⨁_{d ≥ 0} 𝒜 d` be a graded ring, and let `f` and `g` be homogeneous of positive degree. The
inclusion `D₊(g) ⊆ D₊(f)` means that a positive power of `g` is a homogeneous multiple of `f`, that
`f` is invertible in `A_g`, and that `f ^ deg g / g ^ deg f` is invertible in `A₍g₎`. A family of
standard opens covers `D₊(f)` if and only if the corresponding fractions of degree zero generate the
unit ideal of `A₍f₎`, and `D₊(f)` is quasi-compact.

## Main results

* `ProjectiveSpectrum.exists_pow_mem_of_forall_mem_basicOpen`: Let `f` be homogeneous of positive
  degree and `I` an ideal. If every point of `D₊(f)` omits a homogeneous element of `I`, then a
  power of `f` lies in `I`.
* `ProjectiveSpectrum.exists_homogeneous_basicOpen_le`: Every neighbourhood of a point of the
  homogeneous spectrum contains a standard open neighbourhood `D₊(f)` with `f` homogeneous of
  positive degree.
* `ProjectiveSpectrum.exists_pow_eq_mul_of_basicOpen_le`: If `f` and `g` are homogeneous elements of
  positive degree and `D₊(g) ⊆ D₊(f)`, then a positive power of `g` is a homogeneous multiple of
  `f`.
* `ProjectiveSpectrum.exists_finite_basicOpen_refinement`: Let `f` be a homogeneous element of
  positive degree in a graded ring. Every open covering of the projective standard open `D₊(f)`
  admits a finite refinement by projective standard opens `D₊(gᵢ)`, where each `gᵢ` is again
  homogeneous of positive degree.
* `ProjectiveSpectrum.isUnit_algebraMap_away_of_basicOpen_le`: If the projective basic open of a
  positive-degree homogeneous element `g` is contained in that of `f`, then `f` is invertible in the
  localization of the graded ring away from `g`.
* `AlgebraicGeometry.Proj.basicOpen_le_iSup_iff_span_isLocalizationElem_eq_top`: Let `f` and `g i`
  be homogeneous elements of positive degree. Then `D₊(f)` is contained in the union of the `D₊(g
  i)` if and only if the fractions `g i ^ deg(f) / f ^ deg(g i)` generate the unit ideal in `A_(f)`.

## References

* [Stacks Project, Tag 01M4](https://stacks.math.columbia.edu/tag/01M4)
* [Stacks Project, Tag 01MA](https://stacks.math.columbia.edu/tag/01MA)
-/

@[expose] public section

namespace ProjectiveSpectrum

universe u v w

section AddSubmonoidClass

variable {A : Type u} {σ : Type w} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Let `f` be homogeneous of positive degree and `I` an ideal. If every point of `D₊(f)` omits a
homogeneous element of `I`, then a power of `f` lies in `I`. -/
theorem exists_pow_mem_of_forall_mem_basicOpen {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d)
    (I : Ideal A) (h : ∀ x ∈ ProjectiveSpectrum.basicOpen 𝒜 f,
      ∃ s ∈ I, SetLike.IsHomogeneousElem 𝒜 s ∧ s ∉ x.asHomogeneousIdeal) :
    ∃ n : ℕ, f ^ n ∈ I := by
  change f ∈ I.radical
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨hIP, hP⟩
  by_contra hfP
  have hfx : f ∉ P.homogeneousCore 𝒜 := fun h ↦ hfP (Ideal.toIdeal_homogeneousCore_le 𝒜 P h)
  let x : ProjectiveSpectrum 𝒜 :=
    { asHomogeneousIdeal := P.homogeneousCore 𝒜
      isPrime := hP.homogeneousCore
      not_irrelevant_le h := hfx (h (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd hf)) }
  obtain ⟨s, hsI, hs, hsx⟩ := h x hfx
  exact hsx (Ideal.mem_homogeneousCore_of_homogeneous_of_mem hs (hIP hsI))

/-- If `f` and `g` are homogeneous elements of positive degree and `D₊(g) ⊆ D₊(f)`, then
a positive power of `g` is a homogeneous multiple of `f`. -/
theorem exists_pow_eq_mul_of_basicOpen_le {f g : A} {m n : ℕ}
    (hf : f ∈ 𝒜 m) (_hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hfg : ProjectiveSpectrum.basicOpen 𝒜 g ≤ ProjectiveSpectrum.basicOpen 𝒜 f) :
    ∃ e : ℕ, 1 ≤ e ∧ ∃ a : A, SetLike.IsHomogeneousElem 𝒜 a ∧ g ^ e = a * f := by
  obtain ⟨r, hr⟩ := exists_pow_mem_of_forall_mem_basicOpen 𝒜 hg hn (Ideal.span {f})
    fun x hx ↦ ⟨f, Ideal.mem_span_singleton_self f, ⟨m, hf⟩, hfg hx⟩
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp
    (pow_succ g r ▸ (Ideal.span {f}).mul_mem_right g hr : g ^ (r + 1) ∈ Ideal.span {f})
  have hproj := congrArg (fun x ↦ (DirectSum.decompose 𝒜 x ((r + 1) • n) : A)) ha
  rw [DirectSum.decompose_of_mem_same 𝒜 (SetLike.pow_mem_graded (r + 1) hg)] at hproj
  by_cases hmf : m ≤ (r + 1) • n
  · rw [DirectSum.coe_decompose_mul_of_right_mem_of_le 𝒜 hf hmf] at hproj
    exact ⟨r + 1, by lia, _, ⟨_, SetLike.coe_mem _⟩, hproj.symm⟩
  · rw [DirectSum.coe_decompose_mul_of_right_mem_of_not_le 𝒜 hf hmf] at hproj
    exact ⟨r + 1, by lia, 0, ⟨0, zero_mem _⟩, by rw [← hproj, zero_mul]⟩

/-- Every neighbourhood of a point of the homogeneous spectrum contains a standard open
neighbourhood `D₊(f)` with `f` homogeneous of positive degree. -/
theorem exists_homogeneous_basicOpen_le {U : TopologicalSpace.Opens (ProjectiveSpectrum 𝒜)}
    {x : ProjectiveSpectrum 𝒜} (hx : x ∈ U) :
    ∃ (n : ℕ) (f : A), 0 < n ∧ f ∈ 𝒜 n ∧ x ∈ ProjectiveSpectrum.basicOpen 𝒜 f ∧
      ProjectiveSpectrum.basicOpen 𝒜 f ≤ U := by
  obtain ⟨_, ⟨a, rfl⟩, hxa, haU⟩ :=
    (ProjectiveSpectrum.isTopologicalBasis_basic_opens 𝒜).exists_subset_of_mem_open hx U.isOpen
  obtain ⟨n, g, hn, hg, hgx⟩ : ∃ (n : ℕ) (g : A), 0 < n ∧ g ∈ 𝒜 n ∧ g ∉ x.asHomogeneousIdeal := by
    by_contra h
    push Not at h
    exact x.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le 𝒜).mpr fun i hi f hf ↦ h i f hi hf)
  rw [SetLike.mem_coe, ProjectiveSpectrum.basicOpen_eq_union_of_projection 𝒜 a] at hxa
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxa
  have hle : ProjectiveSpectrum.basicOpen 𝒜 (GradedRing.proj 𝒜 i a) ≤ U :=
    ((le_iSup (fun j ↦ ProjectiveSpectrum.basicOpen 𝒜 (GradedRing.proj 𝒜 j a)) i).trans_eq
      (ProjectiveSpectrum.basicOpen_eq_union_of_projection 𝒜 a).symm).trans haU
  refine ⟨i + n, GradedRing.proj 𝒜 i a * g, by lia,
    SetLike.mul_mem_graded (SetLike.coe_mem (DirectSum.decompose 𝒜 a i)) hg, ?_, ?_⟩ <;>
    rw [ProjectiveSpectrum.basicOpen_mul]
  exacts [⟨hi, hgx⟩, inf_le_left.trans hle]

/-- A covering of `D₊(f)` by standard opens of homogeneous elements has a finite subcovering. -/
private theorem finite_homogeneous_subcover {f : A} {d : ℕ}
    (hf : f ∈ 𝒜 d) (hd : 0 < d) {Q : Type*} (g : Q → A) (e : Q → ℕ)
    (hg : ∀ q, g q ∈ 𝒜 (e q))
    (hcover : ProjectiveSpectrum.basicOpen 𝒜 f ≤ ⨆ q, ProjectiveSpectrum.basicOpen 𝒜 (g q)) :
    ∃ t : Finset Q, ∀ x, x ∈ ProjectiveSpectrum.basicOpen 𝒜 f →
      ∃ q ∈ t, x ∈ ProjectiveSpectrum.basicOpen 𝒜 (g q) := by
  obtain ⟨n, hn⟩ := exists_pow_mem_of_forall_mem_basicOpen 𝒜 hf hd (Ideal.span (Set.range g))
    fun x hx ↦ by
      obtain ⟨q, hq⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover hx)
      exact ⟨g q, Ideal.subset_span ⟨q, rfl⟩, ⟨e q, hg q⟩, hq⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hn
  refine ⟨c.support, fun x hx ↦ ?_⟩
  by_contra h
  push Not at h
  refine hx (x.isPrime.mem_of_pow_mem n (hc ▸ Ideal.sum_mem _ fun q hq ↦ ?_))
  exact Ideal.mul_mem_left _ _ (not_not.mp (h q hq))

/-- Let `f` be a homogeneous element of positive degree in a graded ring. Every open covering of
the projective standard open `D₊(f)` admits a finite refinement by projective standard opens
`D₊(gᵢ)`, where each `gᵢ` is again homogeneous of positive degree. -/
theorem exists_finite_basicOpen_refinement {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d)
    {ι : Type v} (U : ι → TopologicalSpace.Opens (ProjectiveSpectrum 𝒜))
    (hU : ProjectiveSpectrum.basicOpen 𝒜 f ≤ ⨆ i, U i) :
    ∃ (n : ℕ) (g : Fin n → A) (e : Fin n → ℕ),
      (∀ i, 0 < e i ∧ g i ∈ 𝒜 (e i)) ∧
      ProjectiveSpectrum.basicOpen 𝒜 f = ⨆ i, ProjectiveSpectrum.basicOpen 𝒜 (g i) ∧
      ∀ i, ∃ j, ProjectiveSpectrum.basicOpen 𝒜 (g i) ≤ U j := by
  have hloc (x : ProjectiveSpectrum.basicOpen 𝒜 f) :
      ∃ (n : ℕ) (g : A) (j : ι), 0 < n ∧ g ∈ 𝒜 n ∧ x.1 ∈ ProjectiveSpectrum.basicOpen 𝒜 g ∧
        ProjectiveSpectrum.basicOpen 𝒜 g ≤ U j ⊓ ProjectiveSpectrum.basicOpen 𝒜 f := by
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (hU x.2)
    obtain ⟨n, g, h⟩ := exists_homogeneous_basicOpen_le 𝒜
      (U := U j ⊓ ProjectiveSpectrum.basicOpen 𝒜 f) ⟨hj, x.2⟩
    exact ⟨n, g, j, h⟩
  choose e g j he hg hxg hgU using hloc
  obtain ⟨t, ht⟩ := finite_homogeneous_subcover 𝒜 hf hd g e hg
    fun x hx ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxg ⟨x, hx⟩⟩
  let q := t.equivFin.symm
  refine ⟨t.card, fun i ↦ g (q i), fun i ↦ e (q i), fun i ↦ ⟨he _, hg _⟩, le_antisymm ?_ ?_,
    fun i ↦ ⟨j (q i), (hgU _).trans inf_le_left⟩⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := ht x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨t.equivFin ⟨y, hy⟩, by simpa [q] using hxy⟩
  · exact iSup_le fun i ↦ (hgU _).trans inf_le_right

end AddSubmonoidClass

section AddSubgroupClass

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]
  {f g : A} {d e : ℕ}

/-- If the projective basic open of a positive-degree homogeneous element `g` is contained in
that of `f`, then `f` is invertible in the localization of the graded ring away from `g`. -/
theorem isUnit_algebraMap_away_of_basicOpen_le
    (hf : f ∈ 𝒜 d) (_hd : 0 < d) (hg : g ∈ 𝒜 e) (he : 0 < e)
    (h : ProjectiveSpectrum.basicOpen 𝒜 g ≤ ProjectiveSpectrum.basicOpen 𝒜 f) :
    IsUnit (algebraMap A (Localization.Away g) f) := by
  obtain ⟨n, -, a, -, hga⟩ := exists_pow_eq_mul_of_basicOpen_le 𝒜 hf _hd hg he h
  rw [IsLocalization.Away.algebraMap_isUnit_iff g]
  exact ⟨n, a, hga.trans (mul_comm a f)⟩

/-- The chart `Spec A₍f₎ ⟶ Proj 𝒜` maps every point into the standard open `D₊(f)`. -/
private theorem base_awayι_mem_basicOpen (hf : f ∈ 𝒜 d) (hd : 0 < d) (x) :
    (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd).toLRSHom.base x ∈
      AlgebraicGeometry.Proj.basicOpen 𝒜 f := by
  rw [← AlgebraicGeometry.Proj.opensRange_awayι 𝒜 f hf hd]
  exact ⟨x, rfl⟩

end AddSubgroupClass

end ProjectiveSpectrum

namespace AlgebraicGeometry.Proj

open HomogeneousLocalization

universe u

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A]
  [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Let `f` and `g i` be homogeneous elements of positive degree. Then `D₊(f)` is
contained in the union of the `D₊(g i)` if and only if the fractions
`g i ^ deg(f) / f ^ deg(g i)` generate the unit ideal in `A_(f)`. -/
theorem basicOpen_le_iSup_iff_span_isLocalizationElem_eq_top
    {ι : Type*} {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d)
    (g : ι → A) (e : ι → ℕ) (hg : ∀ i, g i ∈ 𝒜 (e i)) (he : ∀ i, 0 < e i) :
      AlgebraicGeometry.Proj.basicOpen 𝒜 f ≤
        ⨆ i, AlgebraicGeometry.Proj.basicOpen 𝒜 (g i) ↔
      Ideal.span (Set.range fun i ↦ Away.isLocalizationElem hf (hg i)) = ⊤ := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp
    apply le_antisymm le_top
    intro x _
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (h (ProjectiveSpectrum.base_awayι_mem_basicOpen 𝒜 hf hd x))
    apply TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
    rwa [← AlgebraicGeometry.Proj.awayι_preimage_basicOpen 𝒜 hf hd (hg i) (he i)]
  · intro x hx
    rw [← AlgebraicGeometry.Proj.opensRange_awayι 𝒜 f hf hd] at hx
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr h).ge (Set.mem_univ y))
    apply TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
    rwa [← AlgebraicGeometry.Proj.awayι_preimage_basicOpen 𝒜 hf hd (hg i) (he i)] at hi

end AlgebraicGeometry.Proj
