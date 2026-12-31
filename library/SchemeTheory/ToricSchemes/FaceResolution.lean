/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.FaceComplex

/-!
# The resolution of the boundary of a cone by its faces

Let `J` be a face of a rational cone of dimension `d`.  The module of the lattice points of its
boundary has a resolution by the modules of its proper faces: $0 → k[∂J] → C_{d-1} → … → C_0 → 0$,
where $C_n$ is the product over the proper faces of dimension `n`.  In each degree this is the
complex of the faces that contain a point.  So the depth of $k[∂J]$ is at least `d - 1`, if the
depth of the module of each proper face is at least its dimension ([Dan78, Lemma 3.4.1]).

## Main definitions

* `DCAG.Toric.FaceModules`: the module $C_n$.
* `DCAG.Toric.faceMap`: the differential.
* `DCAG.Toric.boundaryMap`: the map from the module of the boundary.

## Main results

* `DCAG.Toric.exists_faceMap_eq`: the complex is exact in low degrees.
* `DCAG.Toric.boundaryMap_injective`, `DCAG.Toric.exists_boundaryMap_eq`: it resolves the module of
  the boundary.
* `DCAG.Toric.faceDim_le_depth_Ioi_add_one`: the bound for the depth, Lemma 3.4.1.

## References

* [Dan78] V. I. Danilov, *The geometry of toric varieties*, Russian Math. Surveys 33 (1978), 97–154.

## Tags

toric variety, rational cone, resolution, depth
-/

@[expose] public section

open AddMonoidAlgebra Module Finset

namespace DCAG.Toric

universe u v

variable {ι : Type} [Fintype ι] {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module ℚ V]
  {w : ι → Dual ℚ V} {M Λ : AddSubgroup V}

variable (k w) in
/-- The product of the modules of the proper faces of `J` of dimension `n`. -/
abbrev FaceModules (h : M ≤ Λ) (J : Finset ι) (n : ℕ) : Type max u v :=
  ∀ G : {G // G ∈ properFaces w J ∧ faceDim w G = n}, MonomialModule k (conePoints w h (.Ici G.1))

open scoped Classical in
/-- The coefficients of an element of $C_n$ at a point. -/
noncomputable def coeffAt {h : M ≤ Λ} {J : Finset ι} {n : ℕ} (f : FaceModules k w h J n) (v : V)
    (G : Finset ι) : k :=
  if hG : (G ∈ properFaces w J ∧ faceDim w G = n) ∧ v ∈ (conePoints w h (.Ici G)).carrier then
    (f ⟨G, hG.1⟩).coeff ⟨v, hG.2⟩ else 0

section

variable {h : M ≤ Λ} {J : Finset ι} {n : ℕ}

theorem coeffAt_apply (f : FaceModules k w h J n)
    (G : {G // G ∈ properFaces w J ∧ faceDim w G = n})
    (v : (conePoints w h (.Ici G.1)).carrier) : coeffAt f v G = (f G).coeff v :=
  dite_eq_left ⟨G.2, v.2⟩

theorem of_coeffAt_ne_zero {f : FaceModules k w h J n} {v : V} {G : Finset ι}
    (hG : coeffAt f v G ≠ 0) :
    (G ∈ properFaces w J ∧ faceDim w G = n) ∧ v ∈ (conePoints w h (.Ici G)).carrier := by
  by_contra h
  exact hG (dite_eq_right h)

end

open scoped Classical in
variable (k w) in
/-- The restriction from the face of `G` to that of `H`, multiplied by the coefficient of the
boundary. -/
noncomputable def faceRestrict (h : M ≤ Λ) (D : UpperSet (Finset ι)) (G H : Finset ι) :
    MonomialModule k (conePoints w h D) →ₗ[k[coneMonoid w M]]
      MonomialModule k (conePoints w h (.Ici H)) :=
  if hD : D ≤ .Ici H then boundary w k G H • restrict k w h hD else 0

theorem coeff_faceRestrict {h : M ≤ Λ} {D : UpperSet (Finset ι)} {G H : Finset ι} (hD : D ≤ .Ici H)
    (f : MonomialModule k (conePoints w h D)) (v : (conePoints w h (.Ici H)).carrier) :
    (faceRestrict k w h D G H f).coeff v =
      boundary w k G H * f.coeff ⟨v, v.2.1, v.2.2.1, hD v.2.2.2⟩ := by
  rw [faceRestrict, dite_eq_left hD]
  exact congrArg _ (coeff_restrict h hD f v)

open scoped Classical in
variable (k w) in
/-- The differential $C_m → C_n$, which is `0` unless `m = n + 1`. -/
noncomputable def faceMap (h : M ≤ Λ) (J : Finset ι) (m n : ℕ) :
    FaceModules k w h J m →ₗ[k[coneMonoid w M]] FaceModules k w h J n :=
  .pi fun H ↦ ∑ G : {G // G ∈ properFaces w J ∧ faceDim w G = m},
    faceRestrict k w h (.Ici G.1) G.1 H.1 ∘ₗ .proj G

variable (k w) in
/-- The map from the module of the boundary of `J` to $C_n$. -/
noncomputable def boundaryMap (h : M ≤ Λ) (J : Finset ι) (n : ℕ) :
    MonomialModule k (conePoints w h (.Ioi J)) →ₗ[k[coneMonoid w M]] FaceModules k w h J n :=
  .pi fun H ↦ faceRestrict k w h (.Ioi J) J H.1

variable {h : M ≤ Λ} {J : Finset ι} {m n : ℕ}

omit [Fintype ι] in
theorem coeff_sum {X : ConvexSet (coneMonoid w M)} {α : Type*} (s : Finset α)
    (f : α → MonomialModule k X) (v : X.carrier) :
    (∑ a ∈ s, f a).coeff v = ∑ a ∈ s, (f a).coeff v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [sum_insert ha, ih]

/-- At a point the differential is that of the complex of faces. -/
theorem coeff_faceMap (f : FaceModules k w h J m)
    (H : {G // G ∈ properFaces w J ∧ faceDim w G = n})
    (v : (conePoints w h (.Ici H.1)).carrier) :
    (faceMap k w h J m n f H).coeff v = faceDiff w k (coeffAt f v) H := by
  classical
  have h1 : faceMap k w h J m n f H = ∑ G : {G // G ∈ properFaces w J ∧ faceDim w G = m},
      faceRestrict k w h (.Ici G.1) G.1 H.1 (f G) := by
    simp [faceMap]
  rw [h1, coeff_sum, faceDiff_apply, ← sum_subset (subset_univ
    ({G | G ∈ properFaces w J ∧ faceDim w G = m} : Finset (Finset ι))) fun G _ hG ↦ ?_]
  · rw [sum_subtype (p := fun G ↦ G ∈ properFaces w J ∧ faceDim w G = m) _ (by simp)]
    refine sum_congr rfl fun G _ ↦ ?_
    by_cases hGH : G.1 ⊆ H.1
    · rw [coeff_faceRestrict (UpperSet.coe_subset_coe.1 fun _ hK ↦ Finset.Subset.trans hGH hK),
        mul_comm,
        ← coeffAt_apply f G ⟨v, v.2.1, v.2.2.1, hGH.trans v.2.2.2⟩]
    · have h2 : boundary w k G.1 H.1 = 0 := by
        by_contra h; exact hGH (of_boundary_ne_zero h).1.2.1
      simp [faceRestrict, h2]
  · have h2 : coeffAt f v G = 0 := by
      by_contra h
      exact hG (by simpa using (of_coeffAt_ne_zero h).1)
    rw [h2, zero_mul]

theorem coeff_boundaryMap (f : MonomialModule k (conePoints w h (.Ioi J)))
    (H : {G // G ∈ properFaces w J ∧ faceDim w G = n})
    (v : (conePoints w h (.Ici H.1)).carrier) :
    (boundaryMap k w h J n f H).coeff v = boundary w k J H *
      f.coeff ⟨v, v.2.1, v.2.2.1, H.2.1.2.trans_subset v.2.2.2⟩ :=
  coeff_faceRestrict (UpperSet.coe_subset_coe.1 fun _ hK ↦ H.2.1.2.trans_subset hK) f v

/-- The differential at a face depends on the larger faces only. -/
theorem faceDiff_congr {c c' : Finset ι → k} {H : Finset ι}
    (hc : ∀ G, H ∈ properFaces w G → faceDim w H + 1 = faceDim w G → c G = c' G) :
    faceDiff w k c H = faceDiff w k c' H := by
  rw [faceDiff_apply, faceDiff_apply]
  refine sum_congr rfl fun G _ ↦ ?_
  by_cases h1 : boundary w k G H = 0
  · simp [h1]
  · rw [hc G (of_boundary_ne_zero h1).1 (of_boundary_ne_zero h1).2]

theorem coeffAt_eq_zero (f : FaceModules k w h J n) (v : V) {G : Finset ι}
    (hG : ¬ (G ∈ properFaces w J ∧ faceDim w G = n)) : coeffAt f v G = 0 := by
  by_contra h
  exact hG (of_coeffAt_ne_zero h).1

theorem support_coeffAt (f : FaceModules k w h J n) (v : V) :
    (coeffAt f v).support ⊆ {G ∈ properFaces w J | faceDim w G = n} :=
  fun _ hG ↦ (of_coeffAt_ne_zero hG).1

/-- Two elements of $C_n$ are equal if they are at the points of the boundary. -/
theorem faceModules_ext {f g : FaceModules k w h J n}
    (hfg : ∀ v ∈ Λ, (∀ i, 0 ≤ w i v) → J ⊂ zeros w v → ∀ G ⊆ zeros w v, G ∈ properFaces w J →
      faceDim w G = n → coeffAt f v G = coeffAt g v G) : f = g := by
  funext G
  refine MonomialModule.ext fun v ↦ ?_
  rw [← coeffAt_apply, ← coeffAt_apply]
  exact hfg v v.2.1 v.2.2.1 (G.2.1.2.trans_subset v.2.2.2) G v.2.2.2 G.2.1 G.2.2

/-- The coefficients of the differential at a point of the boundary. -/
theorem coeffAt_faceMap (f : FaceModules k w h J m) {v : V} (hv : v ∈ Λ) (hv' : ∀ i, 0 ≤ w i v)
    {H : Finset ι} (hH : H ∈ properFaces w J) (hn : faceDim w H = n) (hHv : H ⊆ zeros w v) :
    coeffAt (faceMap k w h J m n f) v H = faceDiff w k (coeffAt f v) H := by
  rw [← coeff_faceMap f ⟨H, hH, hn⟩ ⟨v, hv, hv', hHv⟩]
  exact coeffAt_apply _ ⟨H, hH, hn⟩ ⟨v, hv, hv', hHv⟩

theorem coeffAt_boundaryMap (f : MonomialModule k (conePoints w h (.Ioi J))) {v : V} (hv : v ∈ Λ)
    (hv' : ∀ i, 0 ≤ w i v) (hJ : J ⊂ zeros w v) {H : Finset ι} (hH : H ∈ properFaces w J)
    (hn : faceDim w H = n) (hHv : H ⊆ zeros w v) :
    coeffAt (boundaryMap k w h J n f) v H = boundary w k J H * f.coeff ⟨v, hv, hv', hJ⟩ := by
  rw [← coeff_boundaryMap f ⟨H, hH, hn⟩ ⟨v, hv, hv', hHv⟩]
  exact coeffAt_apply _ ⟨H, hH, hn⟩ ⟨v, hv, hv', hHv⟩

/-- The composition of two differentials is zero. -/
theorem faceMap_faceMap (f : FaceModules k w h J (n + 1)) (p : ℕ) :
    faceMap k w h J n p (faceMap k w h J (n + 1) n f) = 0 := by
  refine faceModules_ext fun v hv hv' hJ H hHv hH hp ↦ ?_
  rw [coeffAt_faceMap _ hv hv' hH hp hHv]
  rw [faceDiff_congr (c' := faceDiff w k (coeffAt f v)) fun G hG hd ↦ ?_]
  · simp [coeffAt]
  · by_cases h1 : G ∈ properFaces w J ∧ faceDim w G = n
    · exact coeffAt_faceMap f hv hv' h1.1 h1.2 (hG.2.1.trans hHv)
    · rw [coeffAt_eq_zero _ v h1]
      by_contra h
      obtain ⟨K, h2, h3, h4⟩ := exists_of_faceDiff_ne_zero (Ne.symm h)
      have h5 := (of_coeffAt_ne_zero h2).1
      exact h1 ⟨properFaces_subset_of_mem h5.1 h3, by lia⟩

/-- The composition of the differential with the map from the boundary is zero. -/
theorem faceMap_boundaryMap (hn : n + 1 = faceDim w J)
    (f : MonomialModule k (conePoints w h (.Ioi J))) (p : ℕ) :
    faceMap k w h J n p (boundaryMap k w h J n f) = 0 := by
  refine faceModules_ext fun v hv hv' hJ H hHv hH hp ↦ ?_
  rw [coeffAt_faceMap _ hv hv' hH hp hHv]
  rw [faceDiff_congr (c' := f.coeff ⟨v, hv, hv', hJ⟩ • boundary w k J) fun G hG hd ↦ ?_]
  · simp [coeffAt]
  · by_cases h1 : G ∈ properFaces w J ∧ faceDim w G = n
    · rw [coeffAt_boundaryMap f hv hv' hJ h1.1 h1.2 (hG.2.1.trans hHv)]
      exact mul_comm _ _
    · rw [coeffAt_eq_zero _ v h1]
      by_contra h
      obtain ⟨h2, h3⟩ := of_boundary_ne_zero
        (right_ne_zero_of_mul (Ne.symm h : _ * boundary w k J G ≠ 0))
      exact h1 ⟨h2, by lia⟩

/-- An element of $C_n$ has finitely many points with a nonzero coefficient. -/
theorem exists_finset_coeffAt (f : FaceModules k w h J n) :
    ∃ s : Finset V, ∀ v, coeffAt f v ≠ 0 → v ∈ s := by
  classical
  choose s hs using fun G ↦ (f G).exists_finset_coeff
  refine ⟨univ.biUnion s, fun v hv ↦ ?_⟩
  obtain ⟨G, hG⟩ := Function.ne_iff.1 hv
  have h1 := of_coeffAt_ne_zero hG
  exact mem_biUnion.2 ⟨⟨G, h1.1⟩, mem_univ _, hs ⟨G, h1.1⟩ ⟨v, h1.2⟩
    (by rwa [← coeffAt_apply f ⟨G, h1.1⟩ ⟨v, h1.2⟩])⟩

/-- At a point of the boundary, a cycle of $C_n$ is a multiple of the boundary of `J` plus a
boundary. -/
theorem exists_coeffAt_eq [FiniteDimensional ℚ V] (hJ : IsFace w J) {f : FaceModules k w h J n}
    (hf : faceMap k w h J n (n - 1) f = 0) {v : V} (hv : v ∈ Λ) (hv' : ∀ i, 0 ≤ w i v)
    (hJv : J ⊂ zeros w v) :
    ∃ (a : k) (b : Finset ι → k), b.support ⊆ {G ∈ properFaces w J | faceDim w G = n + 1} ∧
      ∀ H ⊆ zeros w v, coeffAt f v H = a * boundary w k J H + faceDiff w k b H := by
  refine exists_eq_add_faceDiff hJ ⟨⟨v, hv', rfl⟩, hJv⟩ (support_coeffAt f v) fun H hH ↦ ?_
  by_contra h1
  obtain ⟨G, h2, h3, h4⟩ := exists_of_faceDiff_ne_zero h1
  have h5 := (of_coeffAt_ne_zero h2).1
  refine h1 ?_
  rw [← coeffAt_faceMap f hv hv' (properFaces_subset_of_mem h5.1 h3) (n := n - 1) (by lia) hH, hf]
  simp [coeffAt]

/-- At every point `v` the coefficients of a cycle in $C_n$ are the differential of a chain of
faces of dimension `n + 1`. -/
private theorem exists_support_subset_coeffAt_eq [FiniteDimensional ℚ V] (hJ : IsFace w J)
    (hn : n + 1 < faceDim w J) {f : FaceModules k w h J n}
    (hf : faceMap k w h J n (n - 1) f = 0) (v : V) :
    ∃ b : Finset ι → k, b.support ⊆ {G ∈ properFaces w J | faceDim w G = n + 1} ∧
      (v ∈ Λ → (∀ i, 0 ≤ w i v) → J ⊂ zeros w v → ∀ H ⊆ zeros w v, faceDim w H = n →
        coeffAt f v H = faceDiff w k b H) := by
  by_cases hv : v ∈ Λ ∧ (∀ i, 0 ≤ w i v) ∧ J ⊂ zeros w v
  · obtain ⟨a, b, hb, h1⟩ := exists_coeffAt_eq hJ hf hv.1 hv.2.1 hv.2.2
    refine ⟨b, hb, fun _ _ _ H hH hd ↦ ?_⟩
    have h2 : boundary w k J H = 0 := by
      by_contra h
      have := (of_boundary_ne_zero h).2
      lia
    rw [h1 H hH, h2, mul_zero, zero_add]
  · exact ⟨0, by simp, fun h1 h2 h3 ↦ (hv ⟨h1, h2, h3⟩).elim⟩

/-- The complex $C_n$ is exact at $C_n$ for `n + 1` less than the dimension of `J`. -/
theorem exists_faceMap_eq [FiniteDimensional ℚ V] (hJ : IsFace w J) (hn : n + 1 < faceDim w J)
    {f : FaceModules k w h J n} (hf : faceMap k w h J n (n - 1) f = 0) :
    ∃ g, faceMap k w h J (n + 1) n g = f := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_coeffAt f
  choose b hb hb' using exists_support_subset_coeffAt_eq hJ hn hf
  refine ⟨fun G ↦ .ofCoeff _ s fun v ↦ b v G, faceModules_ext fun v hv hv' hJv H hHv hH hd ↦ ?_⟩
  rw [coeffAt_faceMap _ hv hv' hH hd hHv]
  by_cases hvs : v ∈ s
  · rw [hb' v hv hv' hJv H hHv hd]
    refine faceDiff_congr fun G hG _ ↦ ?_
    by_cases h1 : G ∈ properFaces w J ∧ faceDim w G = n + 1
    · refine (coeffAt_apply _ ⟨G, h1⟩ ⟨v, hv, hv', hG.2.1.trans hHv⟩).trans ?_
      simp [hvs]
    · rw [coeffAt_eq_zero _ v h1]
      by_contra h
      exact h1 (hb v (Ne.symm h))
  · rw [show coeffAt f v = 0 by by_contra h; exact hvs (hs v h)]
    rw [faceDiff_congr (c' := 0) fun G _ _ ↦ ?_]
    · simp
    · by_contra h
      have h1 := of_coeffAt_ne_zero h
      refine h ((coeffAt_apply _ ⟨G, h1.1⟩ ⟨v, h1.2⟩).trans ?_)
      simp [hvs]

/-- The map from the module of the boundary is injective. -/
theorem boundaryMap_injective [FiniteDimensional ℚ V] (hJ : IsFace w J)
    (hn : n + 1 = faceDim w J) : Function.Injective (boundaryMap k w h J n) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ MonomialModule.ext fun v ↦ ?_
  obtain ⟨H, hH, h1⟩ := exists_boundary_ne_zero (k := k) hJ ⟨⟨v, v.2.2.1, rfl⟩, v.2.2.2⟩
  obtain ⟨h2, h3⟩ := of_boundary_ne_zero h1
  have h4 := coeffAt_boundaryMap (n := n) f v.2.1 v.2.2.1 v.2.2.2 h2 (by lia) hH
  rw [hf, show coeffAt (0 : FaceModules k w h J n) (v : V) H = 0 by simp [coeffAt]] at h4
  exact (mul_eq_zero.1 h4.symm).resolve_left h1

/-- The image of the module of the boundary is the kernel of the differential. -/
theorem exists_boundaryMap_eq [FiniteDimensional ℚ V] (hJ : IsFace w J)
    (hn : n + 1 = faceDim w J) {f : FaceModules k w h J n}
    (hf : faceMap k w h J n (n - 1) f = 0) : ∃ g, boundaryMap k w h J n g = f := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_coeffAt f
  have key (v : V) : ∃ a : k, v ∈ Λ → (∀ i, 0 ≤ w i v) → J ⊂ zeros w v → ∀ H ⊆ zeros w v,
      coeffAt f v H = a * boundary w k J H := by
    by_cases hv : v ∈ Λ ∧ (∀ i, 0 ≤ w i v) ∧ J ⊂ zeros w v
    · obtain ⟨a, b, hb, h1⟩ := exists_coeffAt_eq hJ hf hv.1 hv.2.1 hv.2.2
      refine ⟨a, fun _ _ _ H hH ↦ ?_⟩
      have h2 : b = 0 := by
        by_contra h
        obtain ⟨G, hG⟩ := Function.ne_iff.1 h
        have h3 := (hb hG).2
        have h4 := faceDim_lt hJ (hb hG).1.2
        lia
      rw [h1 H hH, h2, map_zero, Pi.zero_apply, add_zero]
    · exact ⟨0, fun h1 h2 h3 ↦ (hv ⟨h1, h2, h3⟩).elim⟩
  choose a ha using key
  refine ⟨.ofCoeff _ s a, faceModules_ext fun v hv hv' hJv H hHv hH hd ↦ ?_⟩
  rw [coeffAt_boundaryMap _ hv hv' hJv hH hd hHv, MonomialModule.coeff_ofCoeff]
  split_ifs with hvs
  · rw [ha v hv hv' hJv H hHv, mul_comm]
  · rw [show coeffAt f v = 0 by by_contra h; exact hvs (hs v h), mul_zero, Pi.zero_apply]

variable (T : ModuleCat.{max u v} k[coneMonoid w M])

/-- The depth of the cycles of $C_n$. -/
private theorem le_depth_ker_faceMap [FiniteDimensional ℚ V] (hJ : IsFace w J)
    (hK : ∀ K ∈ properFaces w J,
      faceDim w K ≤ T.depth (.of _ (MonomialModule k (conePoints w h (.Ici K)))))
    (hn : n + 1 ≤ faceDim w J) :
    n ≤ T.depth (.of _ (LinearMap.ker (faceMap k w h J n (n - 1)))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g : FaceModules k w h J (n + 1) →ₗ[k[coneMonoid w M]]
        LinearMap.ker (faceMap k w h J n (n - 1)) :=
      (faceMap k w h J (n + 1) n).codRestrict _ fun f ↦ faceMap_faceMap f _
    refine ModuleCat.le_depth_of_exact T
      (f := (LinearMap.ker (faceMap k w h J (n + 1) n)).subtype) (g := g)
      (Submodule.subtype_injective _) (fun f ↦ ?_) (fun f ↦ ?_)
      (ModuleCat.le_depth_pi T fun G ↦ ?_) ?_
    · refine ⟨fun hf ↦ ⟨⟨f, congrArg Subtype.val hf⟩, rfl⟩, ?_⟩
      rintro ⟨f, rfl⟩
      exact Subtype.ext f.2
    · obtain ⟨f', hf'⟩ := exists_faceMap_eq hJ (by lia) f.2
      exact ⟨f', Subtype.ext hf'⟩
    · exact_mod_cast G.2.2 ▸ hK G.1 G.2.1
    · exact_mod_cast add_le_add_left (ih (by lia)) 1

/-- **Lemma 3.4.1** of [Dan78], the bound that Theorem 3.4 uses: if the depth of the module of each
proper face of `J` is at least its dimension, then the depth of the module of the boundary is at
least the dimension of `J` minus one. -/
theorem faceDim_le_depth_Ioi_add_one [FiniteDimensional ℚ V] (hJ : IsFace w J)
    (hK : ∀ K ∈ properFaces w J,
      faceDim w K ≤ T.depth (.of _ (MonomialModule k (conePoints w h (.Ici K))))) :
    faceDim w J ≤ T.depth (.of _ (MonomialModule k (conePoints w h (.Ioi J)))) + 1 := by
  cases hn : faceDim w J with
  | zero => simp
  | succ n =>
    let e : MonomialModule k (conePoints w h (.Ioi J)) →ₗ[k[coneMonoid w M]]
        LinearMap.ker (faceMap k w h J n (n - 1)) :=
      (boundaryMap k w h J n).codRestrict _ fun f ↦ faceMap_boundaryMap hn.symm f _
    have he : Function.Bijective e := by
      refine ⟨fun f g hfg ↦ boundaryMap_injective hJ hn.symm (congrArg Subtype.val hfg), fun f ↦ ?_⟩
      obtain ⟨g, hg⟩ := exists_boundaryMap_eq hJ hn.symm f.2
      exact ⟨g, Subtype.ext hg⟩
    have h1 := (le_depth_ker_faceMap T hJ hK hn.ge).trans (ModuleCat.depth_le_of_retraction T e
      (LinearEquiv.ofBijective e he).symm
        (LinearMap.ext (LinearEquiv.ofBijective e he).symm_apply_apply))
    exact_mod_cast add_le_add_left h1 1

end DCAG.Toric
