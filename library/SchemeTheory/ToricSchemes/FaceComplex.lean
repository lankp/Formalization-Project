/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import SchemeTheory.ToricSchemes.ConePoints
import Mathlib.Algebra.Module.Submodule.Union

/-!
# The complex of the faces of a rational cone

Let `w i`, for `i` in a finite set, be linear forms on a rational vector space of finite dimension.
The faces of their cone span a complex over a field `k`: a face goes to a combination of its faces
of one dimension less.  The coefficients are constructed by induction on the dimension, with the
exactness of the complex: the boundary of a face is a cycle that generates the homology of the
proper faces.

A face `G` is *visible* from `p` if one of the forms that vanish on `G` is negative at `p`.  The
faces of a cone that are visible from a point of its span are acyclic, if some form is positive at
the point.  This is proved by moving from a point inside the cone to `p`: the visible faces grow by
all faces of one facet at a time.

## Main definitions

* `DCAG.Toric.IsFace`: the sets of forms that belong to a face.
* `DCAG.Toric.faceDim`: the dimension of a face.
* `DCAG.Toric.boundary`: the boundary of a face.
* `DCAG.Toric.IsAcyclic`: a set of faces without homology.

## Main results

* `DCAG.Toric.isAcyclic_subfaces`: the faces of a face are acyclic, if it is not the least one.
* `DCAG.Toric.isAcyclic_visibleFaces`: the visible faces are acyclic.

## References

* [Dan78] V. I. Danilov, *The geometry of toric varieties*, Russian Math. Surveys 33 (1978), 97–154.

## Tags

rational cone, face, cellular complex, acyclic
-/

@[expose] public section

open Module Finset

namespace DCAG.Toric

variable {V ι : Type*} [AddCommGroup V] [Module ℚ V] [Fintype ι] (w : ι → Dual ℚ V)

/-- `J` is the set of the forms that vanish on a face: the zeros of a point of the cone. -/
def IsFace (J : Finset ι) : Prop := ∃ v, (∀ i, 0 ≤ w i v) ∧ zeros w v = J

/-- The span of the face of `J`. -/
def faceSpan (J : Finset ι) : Submodule ℚ V := ⨅ i ∈ J, LinearMap.ker (w i)

/-- The dimension of the face of `J`. -/
noncomputable def faceDim (J : Finset ι) : ℕ := finrank ℚ (faceSpan w J)

variable {w}

omit [Fintype ι] in
theorem mem_faceSpan {J : Finset ι} {v : V} : v ∈ faceSpan w J ↔ ∀ i ∈ J, w i v = 0 := by
  simp [faceSpan]

theorem isFace_univ : IsFace w univ := ⟨0, by simp, by ext; simp⟩

variable (w) in
/-- The faces of the face of `J`, itself included. -/
def subfaces (J : Finset ι) : Set (Finset ι) := {G | IsFace w G ∧ J ⊆ G}

variable (w) in
/-- The proper faces of the face of `J`. -/
def properFaces (J : Finset ι) : Set (Finset ι) := {G | IsFace w G ∧ J ⊂ G}

variable (w) in
/-- The faces of the face of `J` that are visible from `p`. -/
def visibleFaces (J : Finset ι) (p : V) : Set (Finset ι) :=
  {G | IsFace w G ∧ J ⊆ G ∧ ∃ i ∈ G, w i p < 0}

theorem properFaces_subset_of_mem {J G : Finset ι} (h : G ∈ properFaces w J) :
    properFaces w G ⊆ properFaces w J := fun _ hH ↦ ⟨hH.1, h.2.trans hH.2⟩

/-! ### Faces and points -/

omit [Fintype ι] in
/-- A positive number `N` with `g i < N * f i` whenever `f i` is positive. -/
theorem exists_forall_lt_mul [Finite ι] (f g : ι → ℚ) :
    ∃ N > 0, ∀ i, 0 < f i → g i < N * f i := by
  have := Fintype.ofFinite ι
  have h0 (i) : 0 ≤ |g i| / |f i| := by positivity
  refine ⟨1 + ∑ i, |g i| / |f i|, by have := sum_nonneg fun i (_ : i ∈ univ) ↦ h0 i; linarith,
    fun i hi ↦ ?_⟩
  have h1 := single_le_sum (fun i _ ↦ h0 i) (mem_univ i)
  have h2 : g i ≤ |g i| / |f i| * f i := by
    rw [abs_of_pos hi, div_mul_cancel₀ _ hi.ne']
    exact le_abs_self _
  nlinarith

theorem IsFace.inter {J K : Finset ι} (hJ : IsFace w J) (hK : IsFace w K) [DecidableEq ι] :
    IsFace w (J ∩ K) := by
  obtain ⟨u, hu, rfl⟩ := hJ
  obtain ⟨v, hv, rfl⟩ := hK
  refine ⟨u + v, fun i ↦ by simpa using add_nonneg (hu i) (hv i), ?_⟩
  ext i
  simp [add_eq_zero_iff_of_nonneg (hu i) (hv i)]

/-- There is a largest face on which the forms of `A` vanish. -/
theorem exists_isFace_forall_subset (A : Finset ι) :
    ∃ K, IsFace w K ∧ A ⊆ K ∧ ∀ G, IsFace w G → A ⊆ G → K ⊆ G := by
  classical
  obtain ⟨K, hK⟩ := (Set.toFinite {K | IsFace w K ∧ A ⊆ K}).exists_minimal
    ⟨univ, isFace_univ, subset_univ A⟩
  refine ⟨K, hK.prop.1, hK.prop.2, fun G hG hA ↦ ?_⟩
  exact (hK.le_of_le ⟨hK.prop.1.inter hG, subset_inter hK.prop.2 hA⟩ inter_subset_left).trans
    inter_subset_right

/-- Let `Z` be a proper face of `J`.  The faces of `J` that do not contain the face of `Z` are those
visible from a point of the span at which some form is positive. -/
theorem exists_visibleFaces_eq {J Z : Finset ι} (hJ : IsFace w J) (hZ : Z ∈ properFaces w J) :
    ∃ p ∈ faceSpan w J, (∃ i, 0 < w i p) ∧ visibleFaces w J p = {G ∈ subfaces w J | ¬ G ⊆ Z} := by
  obtain ⟨q, hq, rfl⟩ := hJ
  obtain ⟨⟨r, hr, rfl⟩, hJZ⟩ := hZ
  obtain ⟨N, hN, h⟩ := exists_forall_lt_mul (w · r) (w · q)
  have hp (i) (hi : i ∈ zeros w r) : w i (q - N • r) = w i q := by simp [(mem_zeros w).1 hi]
  refine ⟨q - N • r, mem_faceSpan.2 fun i hi ↦ ?_, ?_, ?_⟩
  · rw [hp i (hJZ.1 hi)]
    simpa using hi
  · obtain ⟨i, hi, hi'⟩ := exists_of_ssubset hJZ
    exact ⟨i, by rw [hp i hi]; exact lt_of_le_of_ne (hq i) fun h ↦ hi' ((mem_zeros w).2 h.symm)⟩
  · ext G
    refine ⟨fun ⟨h1, h2, i, hi, hi'⟩ ↦ ⟨⟨h1, h2⟩, fun h3 ↦ ?_⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, ?_⟩⟩
    · rw [hp i (h3 hi)] at hi'
      exact (hq i).not_gt hi'
    · obtain ⟨i, hi, hi'⟩ := not_subset.1 h3
      have := h i (lt_of_le_of_ne (hr i) fun h ↦ hi' ((mem_zeros w).2 h.symm))
      exact ⟨i, hi, by simpa using this⟩

theorem faceDim_lt [FiniteDimensional ℚ V] {J K : Finset ι} (hJ : IsFace w J) (h : J ⊂ K) :
    faceDim w K < faceDim w J := by
  obtain ⟨q, -, rfl⟩ := hJ
  obtain ⟨i, hi, hi'⟩ := exists_of_ssubset h
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
    (fun v hv ↦ mem_faceSpan.2 fun i hi ↦ mem_faceSpan.1 hv i (h.1 hi)) fun h1 ↦ hi' ?_)
  have h2 : q ∈ faceSpan w K := h1 ▸ mem_faceSpan.2 fun i hi ↦ (mem_zeros w).1 hi
  exact (mem_zeros w).2 (mem_faceSpan.1 h2 i hi)

omit [Fintype ι] in
/-- On the ray from `q` in the direction `v` there is a last point at which the forms of `Z` are
nonnegative, if one of them is negative at `v`. -/
theorem exists_apply_add_smul_eq_zero {Z : Finset ι} {q v : V} (hq : ∀ i, 0 ≤ w i q)
    (hneg : ∃ j ∈ Z, w j v < 0) :
    ∃ c : ℚ, ∃ j ∈ Z, w j v < 0 ∧ w j (q + c • v) = 0 ∧ ∀ l ∈ Z, 0 ≤ w l (q + c • v) := by
  obtain ⟨j, hj, hj'⟩ := exists_min_image ({j ∈ Z | w j v < 0} : Finset ι)
    (fun j ↦ w j q / - w j v) (by obtain ⟨j, h⟩ := hneg; exact ⟨j, by simpa using h⟩)
  rw [mem_filter] at hj
  refine ⟨w j q / - w j v, j, hj.1, hj.2, ?_, fun l hl ↦ ?_⟩
  · have := hj.2.ne
    simp only [map_add, map_smul, smul_eq_mul]
    field_simp
    ring
  · have h1 := hq l
    have h2 : 0 ≤ w j q / - w j v := div_nonneg (hq j) (by linarith [hj.2])
    rcases le_or_gt 0 (w l v) with h3 | h3
    · simpa using add_nonneg h1 (mul_nonneg h2 h3)
    · have h4 := hj' l (mem_filter.2 ⟨hl, h3⟩)
      rw [le_div_iff₀ (by linarith)] at h4
      simp only [map_add, map_smul, smul_eq_mul]
      linarith

/-- On the span of a face, a facet is the kernel of any form that vanishes on it and not on the
face. -/
theorem mem_faceSpan_of_minimal {J K : Finset ι} (hJ : IsFace w J)
    (hK : Minimal (· ∈ properFaces w J) K)
    {i : ι} (hi : i ∈ K) (hi' : i ∉ J) {v : V} (hv : v ∈ faceSpan w J) (hvi : w i v = 0) :
    v ∈ faceSpan w K := by
  by_contra hvK
  wlog hneg : ∃ j ∈ K, w j v < 0 generalizing v
  · refine this (neg_mem hv) (by simp [hvi]) (by simpa using hvK) ?_
    obtain ⟨j, hj, hj'⟩ : ∃ j ∈ K, w j v ≠ 0 := by simpa [mem_faceSpan] using hvK
    exact ⟨j, hj, by
      simpa using lt_of_le_of_ne (not_lt.1 fun h ↦ hneg ⟨j, hj, h⟩) (Ne.symm hj')⟩
  obtain ⟨q, hq, rfl⟩ := hJ
  obtain ⟨⟨r, hr, rfl⟩, hJK⟩ := hK.prop
  obtain ⟨c, j, hj, hjv, huj, hu⟩ := exists_apply_add_smul_eq_zero hq hneg
  set u := q + c • v
  obtain ⟨N, hN, h⟩ := exists_forall_lt_mul (w · r) (fun l ↦ - w l u)
  have hG (l) (hl : l ∉ zeros w r) : 0 < w l (N • r + u) := by
    have := h l (lt_of_le_of_ne (hr l) fun h ↦ hl ((mem_zeros w).2 h.symm))
    simp only [map_add, map_smul, smul_eq_mul]
    linarith
  have hG' (l) (hl : l ∈ zeros w r) : w l (N • r + u) = w l u := by simp [(mem_zeros w).1 hl]
  have hJG : zeros w q ⊂ zeros w (N • r + u) := by
    refine (ssubset_iff_of_subset fun l hl ↦ ?_).2 ⟨j, ?_, fun h1 ↦ hjv.ne ?_⟩
    · rw [mem_zeros, hG' l (hJK.1 hl)]
      simp [u, (mem_zeros w).1 hl, mem_faceSpan.1 hv l hl]
    · rw [mem_zeros, hG' j hj, huj]
    · exact mem_faceSpan.1 hv j h1
  have h1 : zeros w (N • r + u) ⊆ zeros w r :=
    fun l hl ↦ by_contra fun h2 ↦ (hG l h2).ne' ((mem_zeros w).1 hl)
  have h2 := hK.le_of_le (y := zeros w (N • r + u)) ⟨⟨_, fun l ↦ ?_, rfl⟩, hJG⟩ h1 hi
  · rw [mem_zeros, hG' i hi] at h2
    exact hi' (by simpa [u, hvi] using h2)
  · by_cases hl : l ∈ zeros w r
    · exact (hu l hl).trans_eq (hG' l hl).symm
    · exact (hG l hl).le

/-- A facet has one dimension less. -/
theorem faceDim_add_one_of_minimal [FiniteDimensional ℚ V] {J K : Finset ι} (hJ : IsFace w J)
    (hK : Minimal (· ∈ properFaces w J) K) : faceDim w K + 1 = faceDim w J := by
  obtain ⟨i, hi, hi'⟩ := exists_of_ssubset hK.prop.2
  have hle : faceSpan w K ≤ faceSpan w J := fun v hv ↦
    mem_faceSpan.2 fun i hi ↦ mem_faceSpan.1 hv i (hK.prop.2.1 hi)
  let f : faceSpan w J →ₗ[ℚ] ℚ := (w i).domRestrict (faceSpan w J)
  have h1 : LinearMap.ker f = (faceSpan w K).comap (faceSpan w J).subtype := by
    ext v
    exact ⟨fun h ↦ mem_faceSpan_of_minimal hJ hK hi hi' v.2 h, fun h ↦ mem_faceSpan.1 h i hi⟩
  have h2 : LinearMap.range f = ⊤ := by
    refine LinearMap.range_eq_top.2 (LinearMap.surjective fun h ↦ hi' ?_)
    obtain ⟨q, -, rfl⟩ := hJ
    exact (mem_zeros w).2 congr($h ⟨q, mem_faceSpan.2 fun i hi ↦ (mem_zeros w).1 hi⟩)
  have h3 := f.finrank_range_add_finrank_ker
  rw [h1, h2, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, finrank_top, finrank_self] at h3
  rw [faceDim, faceDim, ← h3, add_comm]

/-! ### The differential -/

variable {k : Type*} [Field k]

variable (w) in
/-- For a differential `d`: `z` is a cycle on the faces of `J` of one dimension less that generates
the homology of the proper faces of `J`, and it is not a boundary. -/
structure IsGenerator (d : (Finset ι → k) → Finset ι → k) (J : Finset ι) (z : Finset ι → k) :
    Prop where
  /-- `z` lives on proper faces of one dimension less. -/
  support : z.support ⊆ {G ∈ properFaces w J | faceDim w G + 1 = faceDim w J}
  /-- `z` is a cycle. -/
  cycle : d z = 0
  /-- A cycle on the proper faces is a multiple of `z` plus a boundary. -/
  generates ⦃c : Finset ι → k⦄ : c.support ⊆ properFaces w J → d c = 0 →
    ∃ (a : k) (b : Finset ι → k), b.support ⊆ properFaces w J ∧ c = a • z + d b
  /-- `z` is not a boundary. -/
  not_boundary ⦃b : Finset ι → k⦄ : b.support ⊆ properFaces w J → d b ≠ z

theorem IsGenerator.congr {d d' : (Finset ι → k) → Finset ι → k} {J : Finset ι} {z : Finset ι → k}
    (h : IsGenerator w d J z) (hd : ∀ c : Finset ι → k, c.support ⊆ properFaces w J → d c = d' c) :
    IsGenerator w d' J z where
  support := h.support
  cycle := by rw [← hd _ (h.support.trans fun _ ↦ And.left), h.cycle]
  generates c hc h0 := by
    obtain ⟨a, b, hb, h1⟩ := h.generates hc ((hd c hc).trans h0)
    exact ⟨a, b, hb, hd b hb ▸ h1⟩
  not_boundary b hb := hd b hb ▸ h.not_boundary hb

open scoped Classical in
variable (w k) in
/-- The boundary of the face of `J`: a combination of its faces of one dimension less. -/
noncomputable def boundary (J : Finset ι) : Finset ι → k :=
  if h : ∃ z, IsGenerator w (fun c ↦ ∑ G : {G // J ⊂ G}, c G • boundary G) J z then h.choose else 0
termination_by Jᶜ.card
decreasing_by exact card_lt_card (compl_ssubset_compl.2 G.2)

variable (w k) in
/-- The differential of the complex of faces. -/
noncomputable def faceDiff : (Finset ι → k) →ₗ[k] Finset ι → k :=
  Fintype.linearCombination k (boundary w k)

theorem faceDiff_eq_sum (c : Finset ι → k) : faceDiff w k c = ∑ G, c G • boundary w k G :=
  Fintype.linearCombination_apply ..

theorem faceDiff_apply (c : Finset ι → k) (H : Finset ι) :
    faceDiff w k c H = ∑ G, c G * boundary w k G H := by
  simp [faceDiff_eq_sum]

open scoped Classical in
private theorem sum_eq_faceDiff {J : Finset ι} {c : Finset ι → k}
    (hc : c.support ⊆ properFaces w J) :
    ∑ G : {G // J ⊂ G}, c G • boundary w k G = faceDiff w k c := by
  rw [faceDiff_eq_sum, ← sum_subset (subset_univ {G | J ⊂ G}) fun G _ hG ↦ ?_]
  · exact (sum_subtype {G | J ⊂ G} (fun G ↦ by simp) fun G ↦ c G • boundary w k G).symm
  · rw [show c G = 0 by by_contra h; exact hG (by simpa using (hc h).2), zero_smul]

/-- The boundary of a face is a generator, if there is one, and `0` else. -/
theorem isGenerator_boundary_or (J : Finset ι) :
    IsGenerator w (faceDiff w k) J (boundary w k J) ∨ boundary w k J = 0 := by
  classical
  by_cases h : ∃ z, IsGenerator w (fun c ↦ ∑ G : {G // J ⊂ G}, c G • boundary w k G) J z
  · rw [boundary, dite_eq_left h]
    exact .inl (h.choose_spec.congr fun c hc ↦ sum_eq_faceDiff hc)
  · rw [boundary, dite_eq_right h]
    exact .inr rfl

theorem isGenerator_boundary {J : Finset ι} (h : ∃ z, IsGenerator w (faceDiff w k) J z) :
    IsGenerator w (faceDiff w k) J (boundary w k J) := by
  classical
  obtain ⟨z, hz⟩ := h
  have h : ∃ z, IsGenerator w (fun c ↦ ∑ G : {G // J ⊂ G}, c G • boundary w k G) J z :=
    ⟨z, hz.congr fun c hc ↦ (sum_eq_faceDiff hc).symm⟩
  rw [boundary, dite_eq_left h]
  exact h.choose_spec.congr fun c hc ↦ sum_eq_faceDiff hc

theorem of_boundary_ne_zero {G H : Finset ι} (h : boundary w k G H ≠ 0) :
    H ∈ properFaces w G ∧ faceDim w H + 1 = faceDim w G := by
  rcases isGenerator_boundary_or (w := w) (k := k) G with h1 | h1
  · exact h1.support h
  · simp [h1] at h

@[simp]
theorem faceDiff_boundary (J : Finset ι) : faceDiff w k (boundary w k J) = 0 := by
  rcases isGenerator_boundary_or (w := w) (k := k) J with h1 | h1
  · exact h1.cycle
  · simp [h1]

@[simp]
theorem faceDiff_faceDiff (c : Finset ι → k) : faceDiff w k (faceDiff w k c) = 0 := by
  simp [faceDiff_eq_sum c]

open scoped Classical in
@[simp]
theorem faceDiff_single (G : Finset ι) (a : k) :
    faceDiff w k (Pi.single G a) = a • boundary w k G := by
  simp [faceDiff]

/-- A face with nonzero coefficient in `d c` is a face of one with nonzero coefficient in `c`. -/
theorem exists_of_faceDiff_ne_zero {c : Finset ι → k} {H : Finset ι} (h : faceDiff w k c H ≠ 0) :
    ∃ G, c G ≠ 0 ∧ H ∈ properFaces w G ∧ faceDim w H + 1 = faceDim w G := by
  rw [faceDiff_apply] at h
  obtain ⟨G, -, hG⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨G, left_ne_zero_of_mul hG, of_boundary_ne_zero (right_ne_zero_of_mul hG)⟩

theorem support_faceDiff_subset {D : Set (Finset ι)} (hD : ∀ G ∈ D, properFaces w G ⊆ D)
    {c : Finset ι → k} (hc : c.support ⊆ D) : (faceDiff w k c).support ⊆ D := fun _ hH ↦
  let ⟨G, h1, h2, _⟩ := exists_of_faceDiff_ne_zero hH
  hD G (hc h1) h2

/-- The differential lowers the dimension by one. -/
theorem faceDiff_indicator (n : ℕ) (c : Finset ι → k) :
    faceDiff w k ({G | faceDim w G = n}.indicator c) =
      {G | faceDim w G + 1 = n}.indicator (faceDiff w k c) := by
  classical
  ext H
  rw [faceDiff_apply, Set.indicator_apply, faceDiff_apply]
  split_ifs with h
  · refine sum_congr rfl fun G _ ↦ ?_
    by_cases h1 : boundary w k G H = 0
    · simp [h1]
    · rw [Set.indicator_of_mem]
      exact (of_boundary_ne_zero h1).2.symm.trans h
  · refine sum_eq_zero fun G _ ↦ ?_
    by_cases h1 : boundary w k G H = 0
    · simp [h1]
    · rw [Set.indicator_of_notMem, zero_mul]
      exact fun h2 ↦ h ((of_boundary_ne_zero h1).2.trans h2)

variable (w k) in
/-- A set of faces is acyclic if every cycle on it is a boundary on it. -/
def IsAcyclic (D : Set (Finset ι)) : Prop :=
  ∀ ⦃c : Finset ι → k⦄, c.support ⊆ D → faceDiff w k c = 0 →
    ∃ b : Finset ι → k, b.support ⊆ D ∧ faceDiff w k b = c

theorem isAcyclic_empty : IsAcyclic w k ∅ := fun c hc _ ↦
  ⟨0, by simp, by simp [Function.support_eq_empty_iff.1 (Set.subset_empty_iff.1 hc)]⟩

omit [Fintype ι] in
private theorem support_add' {D : Set (Finset ι)} {b c : Finset ι → k} (hb : b.support ⊆ D)
    (hc : c.support ⊆ D) : (b + c).support ⊆ D :=
  (Function.support_add b c).trans (Set.union_subset hb hc)

omit [Fintype ι] in
private theorem support_sub' {D : Set (Finset ι)} {b c : Finset ι → k} (hb : b.support ⊆ D)
    (hc : c.support ⊆ D) : (b - c).support ⊆ D :=
  (Function.support_sub b c).trans (Set.union_subset hb hc)

/-- The union of two sets of faces is acyclic if the sets and their intersection are. -/
theorem IsAcyclic.union {D D' : Set (Finset ι)} (hD : ∀ G ∈ D, properFaces w G ⊆ D)
    (hD' : ∀ G ∈ D', properFaces w G ⊆ D') (h : IsAcyclic w k D) (h' : IsAcyclic w k D')
    (hi : IsAcyclic w k (D ∩ D')) : IsAcyclic w k (D ∪ D') := by
  intro c hc h0
  have h1 : (D.indicator c).support ⊆ D := Set.support_indicator_subset
  have h2 : (Dᶜ.indicator c).support ⊆ D' := by
    rw [Set.support_indicator]
    exact fun G hG ↦ (hc hG.2).resolve_left hG.1
  have h3 : faceDiff w k (D.indicator c) + faceDiff w k (Dᶜ.indicator c) = 0 := by
    rw [← map_add, Set.indicator_self_add_compl, h0]
  obtain ⟨b, hb, hb'⟩ := hi (c := faceDiff w k (D.indicator c)) (Set.subset_inter
    (support_faceDiff_subset hD h1) (by
      rw [eq_neg_of_add_eq_zero_left h3, Function.support_neg]
      exact support_faceDiff_subset hD' h2)) (by simp)
  obtain ⟨b₁, h4, h5⟩ := h (support_sub' h1 (hb.trans Set.inter_subset_left)) (by simp [hb'])
  obtain ⟨b₂, h6, h7⟩ := h' (support_add' h2 (hb.trans Set.inter_subset_right))
    (by rw [map_add, hb', add_comm, h3])
  refine ⟨b₁ + b₂, support_add' (h4.trans Set.subset_union_left)
    (h6.trans Set.subset_union_right), ?_⟩
  rw [map_add, h5, h7, sub_add_add_cancel, Set.indicator_self_add_compl]

/-! ### Acyclicity of the faces -/

/-- The faces of a face with a generator are acyclic. -/
theorem isAcyclic_subfaces_of_isGenerator {J : Finset ι} (hJ : IsFace w J)
    (h : IsGenerator w (faceDiff w k) J (boundary w k J)) : IsAcyclic w k (subfaces w J) := by
  classical
  intro c hc h0
  have h1 : (c - Pi.single J (c J)).support ⊆ properFaces w J := fun G hG ↦ by
    have hne : G ≠ J := by rintro rfl; simp at hG
    have hG' : G ∈ subfaces w J := hc (by simpa [hne] using hG)
    exact ⟨hG'.1, hG'.2.ssubset_of_ne hne.symm⟩
  have h2 : faceDiff w k (c - Pi.single J (c J)) = - (c J • boundary w k J) := by simp [h0]
  have h3 : c J = 0 := by
    by_contra h3
    refine h.not_boundary (b := (-(c J)⁻¹) • (c - Pi.single J (c J)))
      ((Function.support_const_smul_subset _ _).trans h1) ?_
    rw [map_smul, h2, smul_neg, neg_smul, neg_neg, inv_smul_smul₀ h3]
  obtain ⟨a, b, hb, h4⟩ := h.generates h1 (by rw [h2, h3]; simp)
  refine ⟨Pi.single J a + b, support_add' (fun G hG ↦ ?_) (hb.trans fun _ h ↦ ⟨h.1, h.2.1⟩), ?_⟩
  · obtain rfl : G = J := by by_contra h; simp [h] at hG
    exact ⟨hJ, subset_rfl⟩
  · rw [map_add, faceDiff_single, ← h4, h3]
    simp

/-- If the proper faces of `J` other than a minimal one `K` form an acyclic set, then the boundary
of `K` is the differential of a chain of faces of the dimension of `K` in that set. -/
private theorem exists_faceDiff_eq_boundary {J K : Finset ι}
    (hK : Minimal (· ∈ properFaces w J) K) (h : IsAcyclic w k (properFaces w J \ {K})) :
    ∃ b : Finset ι → k, b.support ⊆ properFaces w J \ {K} ∧
      (∀ G, b G ≠ 0 → faceDim w G = faceDim w K) ∧ faceDiff w k b = boundary w k K := by
  have hsub : properFaces w K ⊆ properFaces w J \ {K} := fun G hG ↦
    ⟨properFaces_subset_of_mem hK.prop hG, hG.2.ne'⟩
  obtain ⟨b, hb, hb'⟩ := h (c := boundary w k K)
    (fun G hG ↦ hsub (of_boundary_ne_zero hG).1) (by simp)
  refine ⟨{G | faceDim w G = faceDim w K}.indicator b, ?_,
    fun G hG ↦ by_contra fun h1 ↦ hG (Set.indicator_of_notMem
      (s := {G | faceDim w G = faceDim w K}) h1 b), ?_⟩
  · rw [Set.support_indicator]
    exact Set.inter_subset_right.trans hb
  · rw [faceDiff_indicator, hb', Set.indicator_eq_self]
    exact fun G hG ↦ (of_boundary_ne_zero hG).2

/-- A face with a facet whose complement in the boundary is acyclic has a generator. -/
theorem isGenerator_boundary_of_minimal [FiniteDimensional ℚ V] {J K : Finset ι} (hJ : IsFace w J)
    (hK : Minimal (· ∈ properFaces w J) K) (h : IsAcyclic w k (properFaces w J \ {K})) :
    IsGenerator w (faceDiff w k) J (boundary w k J) := by
  classical
  refine isGenerator_boundary ?_
  obtain ⟨b', hb1, hb3, hb2⟩ := exists_faceDiff_eq_boundary hK h
  have hbK : b' K = 0 := by by_contra h; exact (hb1 h).2 rfl
  let z := Pi.single K 1 - b'
  have hz : faceDiff w k z = 0 := by simp [z, hb2]
  have hzK : z K = 1 := by simp [z, hbK]
  have hdim := faceDim_add_one_of_minimal hJ hK
  have hzs : z.support ⊆ {G ∈ properFaces w J | faceDim w G + 1 = faceDim w J} := by
    refine support_sub' (fun G hG ↦ ?_) fun G hG ↦ ⟨(hb1 hG).1, ?_⟩
    · obtain rfl : G = K := by by_contra h; simp [h] at hG
      exact ⟨hK.prop, hdim⟩
    · rw [hb3 G hG, hdim]
  refine ⟨z, hzs, hz, fun c hc h0 ↦ ?_, fun c hc h0 ↦ ?_⟩
  · have hs : (c - c K • z).support ⊆ properFaces w J \ {K} := fun G hG ↦ ⟨support_sub' hc
      ((Function.support_const_smul_subset _ _).trans (hzs.trans fun _ ↦ And.left)) hG,
        fun h1 ↦ hG (by simp [show G = K from h1, hzK])⟩
    obtain ⟨e, he, he'⟩ := h hs (by simp [h0, hz])
    exact ⟨c K, e, he.trans Set.sdiff_subset, by rw [he']; abel⟩
  · obtain ⟨G, h1, h2, -⟩ := exists_of_faceDiff_ne_zero (w := w) (c := c) (H := K)
      (by rw [h0, hzK]; exact one_ne_zero)
    exact h2.2.not_subset (hK.le_of_le (hc h1) h2.2.1)

/-- The equation `n a + b = 0` with `b ≠ 0` has finitely many solutions `n`. -/
private theorem finite_setOf_mul_add_eq_zero {a b : ℚ} (hb : b ≠ 0) :
    {n : ℚ | n * a + b = 0}.Finite := by
  refine Set.Subsingleton.finite fun n (hn : n * a + b = 0) m (hm : m * a + b = 0) ↦ ?_
  have h1 : (n - m) * a = 0 := by linarith
  refine sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right fun h2 ↦ hb ?_)
  simpa [h2] using hn

/-- A point inside a face, from which the segment to `p` meets the hyperplanes of two forms at the
same time only if the forms have the same zeros on the face. -/
theorem exists_zeros_eq_forall_mul_eq {J : Finset ι} (hJ : IsFace w J) (p : V) :
    ∃ q, (∀ i, 0 ≤ w i q) ∧ zeros w q = J ∧ ∀ i j, w i q * w j p = w j q * w i p →
      ∀ v ∈ faceSpan w J, w i v * w j p = w j v * w i p := by
  classical
  obtain ⟨q, hq, rfl⟩ := hJ
  let φ (x : ι × ι) : Dual ℚ V := w x.2 p • w x.1 - w x.1 p • w x.2
  let s : Set (ι × ι) := {x | ∃ v ∈ faceSpan w (zeros w q), φ x v ≠ 0}
  obtain ⟨r, hr, hr'⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (faceSpan w (zeros w q)) (fun x : s ↦ φ x) fun x ↦ x.2
  obtain ⟨N, hN, h⟩ := exists_forall_lt_mul (w · q) (fun i ↦ - w i r)
  have hfin : (⋃ x : s, {n : ℚ | n * φ x q + φ x r = 0}).Finite :=
    Set.finite_iUnion fun x ↦ finite_setOf_mul_add_eq_zero (hr' x)
  obtain ⟨n, hn, hn'⟩ := ((Set.Ioi_infinite N).sdiff hfin).nonempty
  have hz (i) (hi : i ∈ zeros w q) : w i (n • q + r) = 0 := by
    simp [(mem_zeros w).1 hi, mem_faceSpan.1 hr i hi]
  have hpos (i) (hi : i ∉ zeros w q) : 0 < w i (n • q + r) := by
    have h1 : 0 < w i q := lt_of_le_of_ne (hq i) fun h ↦ hi ((mem_zeros w).2 h.symm)
    have h2 := h i h1
    have h3 := mul_lt_mul_of_pos_right (Set.mem_Ioi.1 hn) h1
    simp only [map_add, map_smul, smul_eq_mul]
    linarith
  refine ⟨n • q + r, fun i ↦ if hi : i ∈ zeros w q then (hz i hi).ge else (hpos i hi).le, ?_,
    fun i j hij v hv ↦ ?_⟩
  · ext i
    exact ⟨fun hi ↦ by_contra fun h1 ↦ (hpos i h1).ne' ((mem_zeros w).1 hi),
      fun hi ↦ (mem_zeros w).2 (hz i hi)⟩
  · by_contra h1
    have hs : (i, j) ∈ s := ⟨v, hv, fun h2 ↦ h1 (by simp [φ] at h2; linarith)⟩
    refine hn' (Set.mem_iUnion.2 ⟨⟨_, hs⟩, ?_⟩)
    simp only [map_add, map_smul, smul_eq_mul] at hij
    simp only [φ, Set.mem_ofPred_eq, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith

theorem properFaces_subset_subfaces {J G : Finset ι} (hG : G ∈ subfaces w J) :
    properFaces w G ⊆ subfaces w J := fun _ hH ↦ ⟨hH.1, hG.2.trans hH.2.1⟩

theorem properFaces_subset_visibleFaces {J G : Finset ι} {p : V} (hG : G ∈ visibleFaces w J p) :
    properFaces w G ⊆ visibleFaces w J p := fun _ hH ↦
  let ⟨i, hi, hi'⟩ := hG.2.2
  ⟨hH.1, hG.2.1.trans hH.2.1, i, hH.2.1 hi, hi'⟩

/-- Let `p'` be a point of the span of `J` at which no form of `K` is negative, where `K` is the
largest face on which the forms of `J` and a form `i` with $w_i(p') = 0$ vanish.  Then `p'` lies in
the span of `K`. -/
theorem mem_faceSpan_of_forall_nonneg [DecidableEq ι] {J K : Finset ι} {i : ι} (hK : IsFace w K)
    (hmin : ∀ G, IsFace w G → insert i J ⊆ G → K ⊆ G) {p' : V} (hp' : p' ∈ faceSpan w J)
    (hi : w i p' = 0) (hiK : insert i J ⊆ K) (h : ∀ j ∈ K, 0 ≤ w j p') : p' ∈ faceSpan w K := by
  obtain ⟨r, hr, rfl⟩ := hK
  obtain ⟨N, hN, hN'⟩ := exists_forall_lt_mul (w · r) (fun l ↦ - w l p')
  have h1 (l) (hl : l ∈ zeros w r) : w l (N • r + p') = w l p' := by simp [(mem_zeros w).1 hl]
  have h2 := hmin (zeros w (N • r + p')) ⟨_, fun l ↦ ?_, rfl⟩ fun l hl ↦ ?_
  · exact mem_faceSpan.2 fun j hj ↦ (h1 j hj).symm.trans ((mem_zeros w).1 (h2 hj))
  · by_cases hl : l ∈ zeros w r
    · exact (h l hl).trans_eq (h1 l hl).symm
    · have := hN' l (lt_of_le_of_ne (hr l) fun h ↦ hl ((mem_zeros w).2 h.symm))
      simp only [map_add, map_smul, smul_eq_mul]
      linarith
  · rw [mem_zeros, h1 l (hiK hl)]
    rcases mem_insert.1 hl with rfl | hl
    · exact hi
    · exact mem_faceSpan.1 hp' l hl

variable (w k) in
/-- The faces of the face of `J` that are visible from any point of the span at which some form is
positive are acyclic. -/
def IsAcyclicVisible (J : Finset ι) : Prop :=
  ∀ p ∈ faceSpan w J, (∃ i, 0 < w i p) → IsAcyclic w k (visibleFaces w J p)

omit [Fintype ι] in
/-- On the way from `q` to `p` there is a last point at which all forms that are negative at `p` are
nonnegative or have the same zero as the last of them, `i`. -/
private theorem exists_last_zero [Finite ι] {q p : V} (hq : ∀ i, 0 ≤ w i q)
    (hpos : ∀ i, w i p < 0 → 0 < w i q) (h0 : ∃ i, w i p < 0) :
    ∃ i, w i p < 0 ∧ ∃ t : ℚ, 0 < t ∧ t < 1 ∧ (1 - t) * w i q + t * w i p = 0 ∧
      ∀ j, w j p < 0 → 0 ≤ (1 - t) * w j q + t * w j p → w i q * w j p = w j q * w i p := by
  have := Fintype.ofFinite ι
  obtain ⟨i, hi, himax⟩ := exists_max_image ({i | w i p < 0} : Finset ι)
    (fun i ↦ w i q / (w i q - w i p)) (by simpa [Finset.Nonempty] using h0)
  replace hi : w i p < 0 := (mem_filter.1 hi).2
  have hiq := hpos i hi
  refine ⟨i, hi, w i q / (w i q - w i p), div_pos hiq (by linarith),
    (div_lt_one (by linarith)).2 (by linarith), ?_, fun j hj hj' ↦ ?_⟩
  · have : w i q - w i p ≠ 0 := by linarith
    field_simp
    ring
  · have h1 := himax j (mem_filter.2 ⟨mem_univ j, hj⟩)
    have h2 : 0 < w j q - w j p := by linarith [hq j]
    have h3 : w i q / (w i q - w i p) ≤ w j q / (w j q - w j p) := by
      rw [le_div_iff₀ h2]
      linarith
    have h4 := le_antisymm h1 h3
    rw [div_eq_div_iff h2.ne' (by linarith)] at h4
    linarith

/-- Let `K` be the largest face on which the forms of `J` and a form `i` with $w_i(p) < 0$ vanish.
The faces of `J` visible from `p` are those visible from `p'` and the faces of `K`, if each form
that is negative at `p` and not at `p'` has the zeros of $w_i$. -/
private theorem visibleFaces_eq_union [DecidableEq ι] {J K : Finset ι} {i : ι} {p p' : V}
    (hJK : J ⊆ K) (hiK : i ∈ K) (hKmin : ∀ G, IsFace w G → insert i J ⊆ G → K ⊆ G)
    (hi : w i p < 0) (hneg : ∀ j, w j p' < 0 → w j p < 0)
    (h : ∀ j, w j p < 0 → 0 ≤ w j p' → ∀ v ∈ faceSpan w J, w j v = 0 → w i v = 0) :
    visibleFaces w J p = visibleFaces w J p' ∪ subfaces w K := by
  ext G
  constructor
  · rintro ⟨h1, h2, j, hj, hj'⟩
    by_cases h3 : w j p' < 0
    · exact .inl ⟨h1, h2, j, hj, h3⟩
    · refine .inr ⟨h1, hKmin G h1 (insert_subset ?_ h2)⟩
      obtain ⟨v, -, rfl⟩ := h1
      exact (mem_zeros w).2 (h j hj' (not_lt.1 h3) v
        (mem_faceSpan.2 fun l hl ↦ (mem_zeros w).1 (h2 hl)) ((mem_zeros w).1 hj))
  · rintro (⟨h1, h2, j, hj, hj'⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2, j, hj, hneg j hj'⟩
    · exact ⟨h1, hJK.trans h2, i, h2 hiK, hi⟩

/-- The faces visible from `p'` stay acyclic when all faces of `K` are added, if `p'` lies in the
span of `K` when no form of `K` is negative at it. -/
private theorem isAcyclic_visibleFaces_union {J K : Finset ι} (hJK : K ∈ properFaces w J)
    (ih : IsAcyclicVisible w k K ∧ (K ≠ univ → IsAcyclic w k (subfaces w K))) {p' : V} {i₀ : ι}
    (hi₀ : 0 < w i₀ p') (hac : IsAcyclic w k (visibleFaces w J p'))
    (hp' : (∀ j ∈ K, 0 ≤ w j p') → p' ∈ faceSpan w K) :
    IsAcyclic w k (visibleFaces w J p' ∪ subfaces w K) := by
  by_cases hvis : ∃ j ∈ K, w j p' < 0
  · obtain ⟨j, hj, hj'⟩ := hvis
    rwa [Set.union_eq_self_of_subset_right]
    exact fun G hG ↦ ⟨hG.1, hJK.2.1.trans hG.2, j, hG.2 hj, hj'⟩
  · push Not at hvis
    have hp'K := hp' hvis
    have hKu : K ≠ univ := by
      rintro rfl
      exact hi₀.ne' (mem_faceSpan.1 hp'K i₀ (mem_univ _))
    refine hac.union (fun _ ↦ properFaces_subset_visibleFaces)
      (fun _ ↦ properFaces_subset_subfaces) (ih.2 hKu) ?_
    convert ih.1 p' hp'K ⟨i₀, hi₀⟩ using 1
    ext G
    exact ⟨fun h ↦ ⟨h.1.1, h.2.2, h.1.2.2⟩, fun h ↦ ⟨⟨h.1, hJK.2.1.trans h.2.1, h.2.2⟩, h.1, h.2.1⟩⟩

/-- Let `q` be a point with zeros `J` and `p` a point of the span of `J` with a negative coordinate.
On the segment from `q` to `p` there is a last point `p'` at which a coordinate that is negative at
`p` is zero; it has the listed properties. -/
private theorem exists_mem_faceSpan_zero {J : Finset ι} {q p : V} (hq : ∀ i, 0 ≤ w i q)
    (hqJ : zeros w q = J) (hp : p ∈ faceSpan w J) (h0 : ∃ i, w i p < 0) :
    ∃ i p', w i p < 0 ∧ p' ∈ faceSpan w J ∧ w i p' = 0 ∧ (∀ j, 0 < w j p → 0 < w j p') ∧
      (∀ j, w j p' < 0 → w j p < 0) ∧
      (∀ j, w j p < 0 → 0 ≤ w j p' → w i q * w j p = w j q * w i p) ∧
      ∀ a b, w a q * w b p' = w b q * w a p' → w a q * w b p = w b q * w a p := by
  obtain ⟨i, hi, t, ht0, ht1, hit, hcross⟩ := exists_last_zero hq (fun j hj ↦
    lt_of_le_of_ne (hq j) fun h ↦ hj.ne (mem_faceSpan.1 hp j (hqJ ▸ (mem_zeros w).2 h.symm))) h0
  let p' := (1 - t) • q + t • p
  have hp'w (j) : w j p' = (1 - t) * w j q + t * w j p := by simp [p']
  have hq' : q ∈ faceSpan w J := mem_faceSpan.2 fun i hi ↦ (mem_zeros w).1 (hqJ ▸ hi)
  have hqt (j) : 0 ≤ (1 - t) * w j q := mul_nonneg (by linarith) (hq j)
  refine ⟨i, p', hi, add_mem (Submodule.smul_mem _ _ hq') (Submodule.smul_mem _ _ hp),
    (hp'w i).trans hit, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj hj' ↦
      hcross j hj (hj'.trans_eq (hp'w j)), fun a b hab ↦ ?_⟩
  · rw [hp'w]
    exact add_pos_of_nonneg_of_pos (hqt j) (mul_pos ht0 hj)
  · by_contra h1
    have := mul_nonneg ht0.le (not_lt.1 h1)
    linarith [hp'w j, hqt j]
  · rw [hp'w, hp'w] at hab
    exact mul_left_cancel₀ ht0.ne' (by linarith)

/-- One step on the way from `q` to `p`: the visible faces grow by all faces of one face. -/
private theorem isAcyclic_visibleFaces_of_segment {J : Finset ι}
    (ih : ∀ K ∈ properFaces w J, IsAcyclicVisible w k K ∧ (K ≠ univ → IsAcyclic w k (subfaces w K)))
    {q : V} (hq : ∀ i, 0 ≤ w i q) (hqJ : zeros w q = J) (n : ℕ) :
    ∀ p ∈ faceSpan w J, (∃ i, 0 < w i p) → #{i | w i p < 0} = n →
      (∀ i j, w i p < 0 → w j p < 0 → w i q * w j p = w j q * w i p →
        ∀ v ∈ faceSpan w J, w i v = 0 → w j v = 0) →
      IsAcyclic w k (visibleFaces w J p) := by
  classical
  induction n using Nat.strong_induction_on with | _ n ihn
  intro p hp ⟨i₀, hi₀⟩ hn hgen
  by_cases h0 : ∃ i, w i p < 0
  swap
  · convert isAcyclic_empty (w := w) (k := k)
    ext G
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun ⟨_, _, i, _, hi⟩ ↦ h0 ⟨i, hi⟩
  obtain ⟨i, p', hi, hp', hip', hpos, hneg, hcross, hmul⟩ := exists_mem_faceSpan_zero hq hqJ hp h0
  have hcard : #{i | w i p' < 0} < n := by
    rw [← hn]
    refine card_lt_card ((ssubset_iff_of_subset fun j hj ↦ ?_).2
      ⟨i, by simpa using hi, by simp [hip']⟩)
    simpa using hneg j (by simpa using hj)
  have hac := ihn _ hcard p' hp' ⟨i₀, hpos i₀ hi₀⟩ rfl fun a b ha hb hab ↦
    hgen a b (hneg a ha) (hneg b hb) (hmul a b hab)
  obtain ⟨K, hK, hAK, hKmin⟩ := exists_isFace_forall_subset (w := w) (insert i J)
  have hJK : K ∈ properFaces w J :=
    ⟨hK, (ssubset_insert fun h ↦ hi.ne (mem_faceSpan.1 hp i h)).trans_subset hAK⟩
  rw [visibleFaces_eq_union hJK.2.1 (hAK (mem_insert_self i J)) hKmin hi hneg fun j hj hj' ↦
    hgen j i hj hi (hcross j hj hj').symm]
  exact isAcyclic_visibleFaces_union hJK (ih K hJK) (hpos i₀ hi₀) hac
    (mem_faceSpan_of_forall_nonneg hK hKmin hp' hip' hAK)

/-- The induction on the dimension of the face. -/
private theorem isAcyclicVisible_and [FiniteDimensional ℚ V] (J : Finset ι) (hJ : IsFace w J) :
    IsAcyclicVisible w k J ∧
      (J ≠ univ → IsGenerator w (faceDiff w k) J (boundary w k J)) := by
  classical
  induction h : faceDim w J using Nat.strong_induction_on generalizing J with | _ n ih
  subst h
  have ih' (K) (hK : K ∈ properFaces w J) := ih _ (faceDim_lt hJ hK.2) K hK.1 rfl
  have hvis : IsAcyclicVisible w k J := fun p hp hp' ↦ by
    obtain ⟨q, hq, hqJ, hgen⟩ := exists_zeros_eq_forall_mul_eq hJ p
    refine isAcyclic_visibleFaces_of_segment (fun K hK ↦ ⟨(ih' K hK).1, fun hu ↦
      isAcyclic_subfaces_of_isGenerator hK.1 ((ih' K hK).2 hu)⟩) hq hqJ _ p hp hp' rfl
      fun i j hi hj hij v hv hv0 ↦ ?_
    have h1 := hgen i j hij v hv
    rw [hv0, zero_mul] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right hi.ne
  refine ⟨hvis, fun hu ↦ ?_⟩
  obtain ⟨K, hK⟩ := (Set.toFinite (properFaces w J)).exists_minimal
    ⟨univ, isFace_univ, (subset_univ J).ssubset_of_ne hu⟩
  obtain ⟨p, hp, hp', h1⟩ := exists_visibleFaces_eq hJ hK.prop
  refine isGenerator_boundary_of_minimal hJ hK ?_
  convert hvis p hp hp' using 1
  rw [h1]
  ext G
  refine ⟨fun ⟨h2, h3⟩ ↦ ⟨⟨h2.1, h2.2.1⟩, fun h4 ↦ h3 (h4.antisymm (hK.le_of_le h2 h4))⟩,
    fun ⟨h2, h3⟩ ↦ ⟨⟨h2.1, h2.2.ssubset_of_ne ?_⟩, ?_⟩⟩
  · rintro rfl
    exact h3 hK.prop.2.1
  · rintro rfl
    exact h3 subset_rfl

/-- The faces of the face of `J` that are visible from a point of its span are acyclic, if some form
is positive at the point. -/
theorem isAcyclic_visibleFaces [FiniteDimensional ℚ V] {J : Finset ι} (hJ : IsFace w J) {p : V}
    (hp : p ∈ faceSpan w J) (hp' : ∃ i, 0 < w i p) : IsAcyclic w k (visibleFaces w J p) :=
  (isAcyclicVisible_and J hJ).1 p hp hp'

/-- The boundary of a face, not the least one, generates the homology of its proper faces. -/
theorem isGenerator_boundary_of_isFace [FiniteDimensional ℚ V] {J : Finset ι} (hJ : IsFace w J)
    (hu : J ≠ univ) : IsGenerator w (faceDiff w k) J (boundary w k J) :=
  (isAcyclicVisible_and J hJ).2 hu

/-- The faces of a face, not the least one, are acyclic. -/
theorem isAcyclic_subfaces [FiniteDimensional ℚ V] {J : Finset ι} (hJ : IsFace w J)
    (hu : J ≠ univ) : IsAcyclic w k (subfaces w J) :=
  isAcyclic_subfaces_of_isGenerator hJ (isGenerator_boundary_of_isFace hJ hu)

/-! ### The faces that contain a point -/

/-- The proper faces of `J` that do not contain the face of `Z` are acyclic. -/
theorem isAcyclic_not_subset [FiniteDimensional ℚ V] {J Z : Finset ι} (hJ : IsFace w J)
    (hZ : Z ∈ properFaces w J) : IsAcyclic w k {G ∈ subfaces w J | ¬ G ⊆ Z} := by
  obtain ⟨p, hp, hp', h⟩ := exists_visibleFaces_eq hJ hZ
  exact h ▸ isAcyclic_visibleFaces hJ hp hp'

/-- Exactness for the proper faces of `J` that contain the face of `Z`: a cycle in dimension `n` is
a multiple of the boundary of `J` plus a boundary. -/
theorem exists_eq_add_faceDiff [FiniteDimensional ℚ V] {J Z : Finset ι} (hJ : IsFace w J)
    (hZ : Z ∈ properFaces w J) {n : ℕ} {c : Finset ι → k}
    (hc : c.support ⊆ {G ∈ properFaces w J | faceDim w G = n})
    (h0 : ∀ H ⊆ Z, faceDiff w k c H = 0) :
    ∃ (a : k) (b : Finset ι → k), b.support ⊆ {G ∈ properFaces w J | faceDim w G = n + 1} ∧
      ∀ H ⊆ Z, c H = a * boundary w k J H + faceDiff w k b H := by
  classical
  have hu : J ≠ univ := fun h ↦ hZ.2.not_subset (h ▸ subset_univ Z)
  have hcP : c.support ⊆ properFaces w J := hc.trans fun _ ↦ And.left
  have hs : (faceDiff w k c).support ⊆ {G ∈ subfaces w J | ¬ G ⊆ Z} := fun H hH ↦ by
    obtain ⟨G, h1, h2, -⟩ := exists_of_faceDiff_ne_zero hH
    exact ⟨⟨h2.1, (hcP h1).2.1.trans h2.2.1⟩, fun h ↦ hH (h0 H h)⟩
  obtain ⟨e, he, he'⟩ := isAcyclic_not_subset (k := k) hJ hZ hs (by simp)
  have hs' : e.support ⊆ properFaces w J := fun G hG ↦
    ⟨(he hG).1.1, (he hG).1.2.ssubset_of_ne fun h ↦ (he hG).2 (h ▸ hZ.2.1)⟩
  obtain ⟨a, b, hb, h1⟩ := (isGenerator_boundary_of_isFace (k := k) hJ hu).generates
    (c := c - e) (support_sub' hcP hs') (by simp [he'])
  refine ⟨if n + 1 = faceDim w J then a else 0, {G | faceDim w G = n + 1}.indicator b,
    ?_, fun H hH ↦ ?_⟩
  · rw [Set.support_indicator]
    exact fun G hG ↦ ⟨hb hG.2, hG.1⟩
  · have h2 : e H = 0 := by_contra fun h ↦ (he h).2 hH
    have h3 : c H = a * boundary w k J H + faceDiff w k b H := by
      simpa [h2] using congrFun h1 H
    have h4 (h : boundary w k J H ≠ 0) := (of_boundary_ne_zero h).2
    rw [faceDiff_indicator]
    by_cases hn : faceDim w H = n
    · rw [Set.indicator_of_mem (by simp [hn]), h3]
      split_ifs with h
      · rfl
      · simp [not_not.1 fun h5 ↦ h (hn ▸ h4 h5)]
    · rw [Set.indicator_of_notMem (by simpa using hn),
        show c H = 0 from by_contra fun h ↦ hn (hc h).2]
      split_ifs with h
      · simp [not_not.1 fun h5 ↦ hn (by have := h4 h5; lia)]
      · simp

/-- The boundary of `J` has a nonzero coefficient at a face that contains the face of `Z`. -/
theorem exists_boundary_ne_zero [FiniteDimensional ℚ V] {J Z : Finset ι} (hJ : IsFace w J)
    (hZ : Z ∈ properFaces w J) : ∃ H ⊆ Z, boundary w k J H ≠ 0 := by
  by_contra h
  push Not at h
  have hu : J ≠ univ := fun h ↦ hZ.2.not_subset (h ▸ subset_univ Z)
  obtain ⟨b, hb, hb'⟩ := isAcyclic_not_subset (k := k) hJ hZ (c := boundary w k J)
    (fun H hH ↦ ⟨⟨(of_boundary_ne_zero hH).1.1, (of_boundary_ne_zero hH).1.2.1⟩,
      fun h1 ↦ hH (h H h1)⟩) (by simp)
  refine (isGenerator_boundary_of_isFace hJ hu).not_boundary (hb.trans fun G hG ↦
    ⟨hG.1.1, hG.1.2.ssubset_of_ne ?_⟩) hb'
  rintro rfl
  exact hG.2 hZ.2.1

end DCAG.Toric
