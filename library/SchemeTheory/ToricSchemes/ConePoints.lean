/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Order.UpperLower.Principal
public import Preliminaries.CommutativeAlgebra.Depth.Ext
public import SchemeTheory.ToricSchemes.MonomialModule

/-!
# Lattice points of the faces of a rational cone

Let `w i`, for `i` in a finite set, be linear forms on a rational vector space `V`; they define the
cone of the `v` with $w_i(v) ≥ 0$ for all `i`.  A face of the cone is given by the set `J` of the
forms that vanish on it, and larger sets belong to smaller faces.  So a union of faces is given by
an upper set `D` of sets of indices, the face of `J` by $\{K : J ⊆ K\}$ and its boundary by $\{K : J
⊊ K\}$.

For subgroups `M ⊆ Λ` of `V` the monomials with exponents in `Λ` and in the faces of `D` span a
module over the ring of the points of the cone in `M`.

## Main definitions

* `DCAG.Toric.zeros`: the set of the forms that vanish at a point.
* `DCAG.Toric.coneMonoid`: the points of the cone in `M`.
* `DCAG.Toric.conePoints`: the points in `Λ` of a union of faces.

## Main results

* `DCAG.Toric.depth_conePoints_le`: the depth does not grow when `Λ` becomes smaller [Dan78, Lemma
  3.4.2].
* `DCAG.Toric.exists_addSubgroup_forall_apply_le`: there is a larger `Λ` in which the points inside
  a face are $e + v$ for a point `e` inside the face and the points `v` of the face [Dan78, 3.4.3].
* `DCAG.Toric.le_depth_Ici_of_le_depth_Ioi`: for such a `Λ`, the depth of the module of the face is
  at least that of the module of the boundary plus one.

## References

* [Dan78] V. I. Danilov, *The geometry of toric varieties*, Russian Math. Surveys 33 (1978), 97–154.

## Tags

toric variety, rational cone, face, depth
-/

@[expose] public section

open AddMonoidAlgebra Module CategoryTheory

namespace DCAG.Toric

variable {V ι : Type*} [AddCommGroup V] [Module ℚ V] [Fintype ι] (w : ι → Dual ℚ V)

/-- The set of the forms that vanish at `v`. -/
def zeros (v : V) : Finset ι := {i | w i v = 0}

@[simp]
theorem mem_zeros {v : V} {i : ι} : i ∈ zeros w v ↔ w i v = 0 := by simp [zeros]

/-- The points in `M` of the cone. -/
def coneMonoid (M : AddSubgroup V) : AddSubmonoid V where
  carrier := {v | v ∈ M ∧ ∀ i, 0 ≤ w i v}
  zero_mem' := by simp
  add_mem' hu hv := ⟨M.add_mem hu.1 hv.1, fun i ↦ by simpa using add_nonneg (hu.2 i) (hv.2 i)⟩

omit [Fintype ι] in
theorem mem_coneMonoid {M : AddSubgroup V} {v : V} :
    v ∈ coneMonoid w M ↔ v ∈ M ∧ ∀ i, 0 ≤ w i v := .rfl

variable {w} in
/-- Fewer forms vanish at a sum of points of the cone. -/
theorem zeros_add_subset {u v : V} (hu : ∀ i, 0 ≤ w i u) (hv : ∀ i, 0 ≤ w i v) :
    zeros w (u + v) ⊆ zeros w u := fun i hi ↦ by
  have := hu i; have := hv i
  simp only [mem_zeros, map_add] at hi ⊢
  linarith

variable {M Λ Λ' : AddSubgroup V}

/-- The points in `Λ` of the union of the faces of `D`. -/
def conePoints (h : M ≤ Λ) (D : UpperSet (Finset ι)) : ConvexSet (coneMonoid w M) where
  carrier := {v | v ∈ Λ ∧ (∀ i, 0 ≤ w i v) ∧ zeros w v ∈ D}
  mem_of_add_add v hv u hu u' hu' h' := by
    have h1 (i) : 0 ≤ w i (v + u) := by simpa using add_nonneg (hv.2.1 i) (hu.2 i)
    exact ⟨Λ.add_mem hv.1 (h hu.1), h1, D.upper (zeros_add_subset h1 hu'.2) h'.2.2⟩

variable {w} in
theorem mem_conePoints {h : M ≤ Λ} {D : UpperSet (Finset ι)} {v : V} :
    v ∈ (conePoints w h D).carrier ↔ v ∈ Λ ∧ (∀ i, 0 ≤ w i v) ∧ zeros w v ∈ D := .rfl

universe u v

variable {k : Type u} [CommRing k] {V : Type v} [AddCommGroup V] [Module ℚ V] {w : ι → Dual ℚ V}
  {M Λ Λ' : AddSubgroup V} (T : ModuleCat.{max u v} k[coneMonoid w M])

variable (k w) in
/-- The restriction $χ^v ↦ χ^v$ or `0` to a smaller union of faces. -/
noncomputable def restrict (h : M ≤ Λ) {D D' : UpperSet (Finset ι)} (hD : D ≤ D') :
    MonomialModule k (conePoints w h D) →ₗ[k[coneMonoid w M]]
      MonomialModule k (conePoints w h D') :=
  MonomialModule.shift k _ _ 0 fun v hv u hu hvu ↦ by
    simp only [add_zero] at hvu ⊢
    exact iff_of_true ⟨hvu.1, hvu.2.1, hD hvu.2.2⟩
      ⟨hv.1, hv.2.1, D'.upper (zeros_add_subset hv.2.1 hu.2) hvu.2.2⟩

theorem coeff_restrict (h : M ≤ Λ) {D D' : UpperSet (Finset ι)} (hD : D ≤ D')
    (f : MonomialModule k (conePoints w h D)) (v : (conePoints w h D').carrier) :
    (restrict k w h hD f).coeff v = f.coeff ⟨v, v.2.1, v.2.2.1, hD v.2.2.2⟩ := by
  refine (MonomialModule.coeff_shiftₗ_of_mem f v (e := 0) ?_).trans (by simp)
  simpa using ⟨v.2.1, v.2.2.1, hD v.2.2.2⟩

theorem restrict_surjective (h : M ≤ Λ) {D D' : UpperSet (Finset ι)} (hD : D ≤ D') :
    Function.Surjective (restrict k w h hD) := fun f ↦ by
  refine ⟨MonomialModule.shiftₗ k _ _ 0 f, MonomialModule.ext fun v ↦ ?_⟩
  rw [coeff_restrict, MonomialModule.coeff_shiftₗ_of_mem _ _ (by simp [v.2])]
  simp

/-- **Lemma 3.4.2** of [Dan78]: for `Λ ⊆ Λ'` the module of the points in `Λ` is a direct summand of
the module of the points in `Λ'`, so its depth is at least as large. -/
theorem depth_conePoints_le (h : M ≤ Λ) (h' : Λ ≤ Λ') (D : UpperSet (Finset ι)) :
    T.depth (.of _ (MonomialModule k (conePoints w (h.trans h') D))) ≤
      T.depth (.of _ (MonomialModule k (conePoints w h D))) := by
  refine ModuleCat.depth_le_of_retraction T
    (MonomialModule.shift k _ _ 0 fun v hv u hu hvu ↦ ?_)
    (MonomialModule.shift k _ _ 0 fun v hv u hu hvu ↦ ?_) ?_
  · simp only [add_zero] at hvu ⊢
    exact iff_of_true ⟨Λ.add_mem hv.1 (h hu.1), hvu.2⟩ ⟨h' hv.1, hv.2⟩
  · simp only [add_zero] at hvu ⊢
    exact iff_of_true ⟨h' hvu.1, hvu.2⟩
      ⟨(Λ.add_mem_cancel_right (h hu.1)).1 hvu.1, hv.2⟩
  · ext f v
    have h1 : (v : V) - 0 ∈ (conePoints w (h.trans h') D).carrier := by
      simpa using ⟨h' v.2.1, v.2.2⟩
    simp only [LinearMap.comp_apply, MonomialModule.shift_apply, LinearMap.id_apply]
    rw [MonomialModule.coeff_shiftₗ_of_mem _ _ h1,
      MonomialModule.coeff_shiftₗ_of_mem _ _ (by simp [v.2])]
    simp

/-- A nonnegative value that is an integral multiple of a positive number is a natural multiple. -/
private theorem exists_nat_mul_eq {x c : ℚ} (hc : 0 < c) (hx : 0 ≤ x) (h : ∃ z : ℤ, x = z * c) :
    ∃ a : ℕ, 0 < a ∧ (x ≠ 0 → x = a * c) := by
  by_cases h0 : x = 0
  · exact ⟨1, one_pos, fun h' ↦ (h' h0).elim⟩
  · obtain ⟨z, rfl⟩ := h
    have : 0 < z := by exact_mod_cast pos_of_mul_pos_left (lt_of_le_of_ne hx (Ne.symm h0)) hc.le
    exact ⟨z.toNat, by lia, fun _ ↦ by rw [← Int.cast_natCast, Int.toNat_of_nonneg this.le]⟩

/-- If `x = a c` and `N = a b`, then `c = b (N⁻¹ x)`. -/
private theorem eq_natCast_mul_inv_mul {a b N : ℕ} {c x : ℚ} (ha : 0 < a) (hN : (0 : ℚ) < N)
    (hb : N = a * b) (hx : x = a * c) : c = b * ((N : ℚ)⁻¹ * x) := by
  have : (0 : ℚ) < a := by exact_mod_cast ha
  have hb' : (N : ℚ) = a * b := by exact_mod_cast hb
  have hb0 : (b : ℚ) ≠ 0 := by rintro h; simp [hb', h] at hN
  rw [hx, hb']
  field_simp

/-- A positive integral multiple of a positive number is at least that number. -/
private theorem le_intCast_mul {z : ℤ} {x : ℚ} (hx : 0 < x) (h : 0 < z * x) : x ≤ z * x := by
  have : 0 < z := by exact_mod_cast pos_of_mul_pos_left h hx.le
  exact le_mul_of_one_le_left hx.le (by exact_mod_cast this)

omit [Fintype ι] in
/-- **3.4.3** of [Dan78]: let the values of each form on `Λ` be multiples of a positive number, and
let `e₀ ∈ Λ` be a point of the cone.  Then there are a subgroup `Λ' ⊇ Λ` with the same property and
a positive multiple `e ∈ Λ'` of `e₀` such that $w_i(e)$ is the least positive value of $w_i$ on
`Λ'`, for all `i` with $w_i(e) ≠ 0$. -/
theorem exists_addSubgroup_forall_apply_le [Finite ι]
    (hΛ : ∀ i, ∃ c > 0, ∀ v ∈ Λ, ∃ z : ℤ, w i v = z * c) {e₀ : V} (h₀ : e₀ ∈ Λ)
    (hpos : ∀ i, 0 ≤ w i e₀) :
    ∃ Λ' ≥ Λ, (∀ i, ∃ c > 0, ∀ v ∈ Λ', ∃ z : ℤ, w i v = z * c) ∧
      ∃ e ∈ Λ', (∃ q : ℚ, 0 < q ∧ e = q • e₀) ∧
      ∀ i, w i e ≠ 0 → ∀ v ∈ Λ', 0 < w i v → w i e ≤ w i v := by
  classical
  have := Fintype.ofFinite ι
  choose c hc hΛ using hΛ
  choose a ha ha' using fun i ↦ exists_nat_mul_eq (hc i) (hpos i) (hΛ i e₀ h₀)
  let N := ∏ i, a i
  have hN : (0 : ℚ) < N := by exact_mod_cast Finset.prod_pos fun i _ ↦ ha i
  let e := (N : ℚ)⁻¹ • e₀
  have key (i) (hi : w i e₀ ≠ 0) (v) (hv : v ∈ Λ ⊔ AddSubgroup.zmultiples e) :
      ∃ z : ℤ, w i v = z * w i e := by
    obtain ⟨x, hx, y, ⟨m, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hv
    obtain ⟨z, hz⟩ := hΛ i x hx
    obtain ⟨b, hb⟩ : a i ∣ N := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    refine ⟨z * b + m, ?_⟩
    have h1 : c i = b * w i e := (eq_natCast_mul_inv_mul (ha i) hN hb (ha' i hi)).trans
      (by simp [e])
    simp [hz, h1]
    ring
  have he (i) (hi : w i e₀ ≠ 0) : 0 < w i e := by
    simpa [e] using mul_pos (inv_pos.2 hN) (lt_of_le_of_ne (hpos i) hi.symm)
  refine ⟨Λ ⊔ .zmultiples e, le_sup_left, fun i ↦ ?_, e, le_sup_right (a := Λ)
    (AddSubgroup.mem_zmultiples e), ⟨_, inv_pos.2 hN, rfl⟩, fun i hi v hv hv' ↦ ?_⟩
  · by_cases hi : w i e₀ = 0
    · refine ⟨c i, hc i, fun v hv ↦ ?_⟩
      obtain ⟨x, hx, y, ⟨m, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hv
      obtain ⟨z, hz⟩ := hΛ i x hx
      exact ⟨z, by simp [e, hi, hz]⟩
    · exact ⟨w i e, he i hi, key i hi⟩
  · have hi : w i e₀ ≠ 0 := fun h ↦ hi (by simp [e, h])
    obtain ⟨z, hz⟩ := key i hi v hv
    exact hz ▸ le_intCast_mul (he i hi) (hz ▸ hv')

section Face

variable {J : Finset ι} {e : V}

theorem add_mem_conePoints_Ici {h : M ≤ Λ} (he : e ∈ Λ) (hpos : ∀ i, 0 ≤ w i e)
    (heJ : zeros w e = J) {v : V} (hv : v ∈ (conePoints w h (.Ici J)).carrier) :
    v + e ∈ (conePoints w h (.Ici J)).carrier := by
  refine ⟨Λ.add_mem hv.1 he, fun i ↦ by simpa using add_nonneg (hv.2.1 i) (hpos i), fun i hi ↦ ?_⟩
  have h1 : w i v = 0 := by simpa using hv.2.2 hi
  have h2 : w i e = 0 := by simpa [← heJ] using hi
  simp [h1, h2]

/-- A point of the face that is not in its interior stays in the face after subtraction of `e`. -/
theorem sub_mem_conePoints_Ici {h : M ≤ Λ} (he : e ∈ Λ) (heJ : zeros w e = J)
    (hmin : ∀ i, w i e ≠ 0 → ∀ v ∈ Λ, 0 < w i v → w i e ≤ w i v) {v : V}
    (hv : v ∈ (conePoints w h (.Ici J)).carrier) (hvJ : zeros w v = J) :
    v - e ∈ (conePoints w h (.Ici J)).carrier := by
  refine ⟨Λ.sub_mem hv.1 he, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hi : w i e = 0
    · simpa [hi] using hv.2.1 i
    · have h3 : w i v ≠ 0 := by rwa [Ne, ← mem_zeros, hvJ, ← heJ, mem_zeros]
      simpa using hmin i hi v hv.1 (lt_of_le_of_ne (hv.2.1 i) h3.symm)
  · have h3 : w i v = 0 := by simpa using hv.2.2 hi
    have h4 : w i e = 0 := by simpa [← heJ] using hi
    simp [h3, h4]

variable (k) in
/-- The multiplication by $χ^e$ on the module of the points in `Λ` of the face of `J`, for a point
`e` of the face. -/
noncomputable def mulFace (h : M ≤ Λ) (he : e ∈ Λ) (hpos : ∀ i, 0 ≤ w i e) (heJ : zeros w e = J) :
    Module.End k[coneMonoid w M] (MonomialModule k (conePoints w h (.Ici J))) :=
  MonomialModule.shift k _ _ e fun v hv u hu h' ↦ by
    have h1 (i) : 0 ≤ w i (v + u) := by simpa using add_nonneg (hv.2.1 i) (hu.2 i)
    exact iff_of_true ⟨Λ.add_mem hv.1 (h hu.1), h1, h'.2.2.trans (zeros_add_subset h1 hpos)⟩
      (add_mem_conePoints_Ici he hpos heJ hv)

variable {h : M ≤ Λ} {he : e ∈ Λ} {hpos : ∀ i, 0 ≤ w i e} {heJ : zeros w e = J}

theorem mulFace_pow_apply (n : ℕ) (f) :
    (mulFace k h he hpos heJ ^ n) f = MonomialModule.shiftₗ k _ _ (n • e) f := by
  induction n with
  | zero => simp [MonomialModule.shiftₗ_zero]
  | succ n ih =>
    have hXn {v : V} (hv : v ∈ (conePoints w h (.Ici J)).carrier) :
        v + n • e ∈ (conePoints w h (.Ici J)).carrier := by
      clear ih
      induction n with
      | zero => simpa using hv
      | succ n ih => simpa [succ_nsmul, add_assoc] using add_mem_conePoints_Ici he hpos heJ ih
    rw [pow_succ', Module.End.mul_apply, ih, succ_nsmul,
      ← MonomialModule.shiftₗ_comp fun v hv _ ↦ hXn hv]
    rfl

theorem mulFace_injective : Function.Injective (mulFace k h he hpos heJ) := fun f f' hf ↦ by
  ext v
  have h1 := congr(($hf).coeff ⟨v + e, add_mem_conePoints_Ici he hpos heJ v.2⟩)
  simp only [mulFace, MonomialModule.shift_apply] at h1
  rw [MonomialModule.coeff_shiftₗ_of_mem _ _ (by simp [v.2]),
    MonomialModule.coeff_shiftₗ_of_mem _ _ (by simp [v.2])] at h1
  simpa using h1

/-- The cokernel of the multiplication by $χ^e$ is the module of the boundary, if the values of the
forms at `e` are the least positive ones. -/
theorem exact_mulFace_restrict
    (hmin : ∀ i, w i e ≠ 0 → ∀ v ∈ Λ, 0 < w i v → w i e ≤ w i v) :
    Function.Exact (mulFace k h he hpos heJ) (restrict k w h (UpperSet.Ici_le_Ioi J)) := by
  refine fun f ↦ ⟨fun hf ↦ ?_, ?_⟩
  · refine ⟨MonomialModule.shiftₗ k _ _ (-e) f, MonomialModule.ext fun v ↦ ?_⟩
    simp only [mulFace, MonomialModule.shift_apply]
    by_cases h1 : (v : V) - e ∈ (conePoints w h (.Ici J)).carrier
    · rw [MonomialModule.coeff_shiftₗ_of_mem _ _ h1,
        MonomialModule.coeff_shiftₗ_of_mem _ _ (by simp [v.2])]
      simp
    · have h2 : J ⊂ zeros w v := LE.le.ssubset_of_ne v.2.2.2 fun h2 ↦
        h1 (sub_mem_conePoints_Ici he heJ hmin v.2 h2.symm)
      have h3 := congr(($hf).coeff ⟨v, v.2.1, v.2.2.1, h2⟩)
      rw [coeff_restrict] at h3
      rw [MonomialModule.coeff_shiftₗ_of_notMem _ _ h1]
      exact h3.symm
  · rintro ⟨f, rfl⟩
    ext v
    have h2 : J ⊂ zeros w v := v.2.2.2
    rw [coeff_restrict, mulFace, MonomialModule.shift_apply,
      MonomialModule.coeff_shiftₗ_of_notMem _ _ fun h1 ↦ ?_]
    · rfl
    · refine h2.not_subset fun i hi ↦ ?_
      rw [← heJ]
      have h3 := h1.2.1 i
      have h4 := hpos i
      rw [mem_zeros] at hi ⊢
      simp only [map_sub, hi] at h3
      linarith

/-- Let `J` be a set of forms and `e ∈ Λ` a point at which exactly the forms of `J` vanish and the
others have their least positive value on `Λ`.  Multiplication by $χ^e$ has as cokernel the module
of the boundary of the face of `J`; so the depth of the module of the face is at least that of the
module of the boundary plus one. -/
theorem le_depth_Ici_of_le_depth_Ioi (hM : ∀ v : V, ∃ n : ℕ, 0 < n ∧ n • v ∈ M)
    (hT : ∀ u : coneMonoid w M, u ≠ 0 → ∀ x : T, (single u 1 : k[coneMonoid w M]) • x = 0)
    (h : M ≤ Λ) (he : e ∈ Λ) (he0 : e ≠ 0) (hpos : ∀ i, 0 ≤ w i e)
    (heJ : zeros w e = J) (hmin : ∀ i, w i e ≠ 0 → ∀ v ∈ Λ, 0 < w i v → w i e ≤ w i v) {d : ℕ}
    (hd : d ≤ T.depth (.of _ (MonomialModule k (conePoints w h (.Ioi J)))) + 1) :
    d ≤ T.depth (.of _ (MonomialModule k (conePoints w h (.Ici J)))) := by
  obtain ⟨n, hn0, hn⟩ := hM e
  have hne : n • e ∈ coneMonoid w M :=
    ⟨hn, fun i ↦ by simpa using mul_nonneg n.cast_nonneg (hpos i)⟩
  refine ModuleCat.le_depth_of_pow_eq_smul T (φ := mulFace k h he hpos heJ)
    (g := restrict k w h (UpperSet.Ici_le_Ioi J)) (n := n) (a := single ⟨n • e, hne⟩ 1)
    mulFace_injective (exact_mulFace_restrict hmin) (restrict_surjective h _) ?_ ?_ hd
  · ext f : 1
    rw [mulFace_pow_apply]
    simp [MonomialModule.single_smul]
  · refine hT _ fun h1 ↦ he0 ?_
    have h2 : (n : ℚ) • e = 0 := (Nat.cast_smul_eq_nsmul ℚ n e).trans congr(($h1 : V))
    exact (smul_eq_zero.1 h2).resolve_left (by exact_mod_cast hn0.ne')

end Face

end DCAG.Toric
