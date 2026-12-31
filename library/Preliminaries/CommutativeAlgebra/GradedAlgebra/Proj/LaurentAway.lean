/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GradedAlgebra/Proj/LaurentAway.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.GradedAlgebra.Proj.StandardOpenBaseChange
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Localization at a homogeneous element of degree one

Let `A` be an `ℕ`-graded ring, `f ∈ A` homogeneous of degree `d`, and `A₍f₎` the part of `A[1/f]` of
degree `0`. If `d = 1`, then `A[1/f]` is the ring of Laurent polynomials over `A₍f₎` in `f`.

## Main definitions

* `DCAG.GradedLaurent.awayUnit`: the image of `f` in `A[1/f]`, as a unit.

## Main results

* `DCAG.GradedLaurent.twistAway_eq_span_zpow`: the part of `A[1/f]` of degree `k * d` is
  `A₍f₎ ∙ f ^ k`, for `k : ℤ`.
* `DCAG.GradedLaurent.linearIndependent_coe_awayUnit_zpow`: if `d ≠ 0`, then the powers `f ^ k` for
  `k : ℤ` are linearly independent over `A₍f₎`.

## Implementation notes

The hypothesis `d = 1` is needed: if `deg x = 2` and `deg y = 1`, then the powers of `x` do not
generate `k[x, y][1/x]`.

## References

* [Stacks Project, Tag 01ML](https://stacks.math.columbia.edu/tag/01ML)
* [Stacks Project, Tag 01M4](https://stacks.math.columbia.edu/tag/01M4)
-/

@[expose] public noncomputable section

namespace DCAG.GradedLaurent

open HomogeneousLocalization DCAG.ProjStandardOpenBaseChange

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

/-! ### Integer powers of the inverted element -/

/-- The image of `f` in the localization `A[1/f]`, as a unit. -/
def awayUnit (f : A) : (Localization.Away f)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit f).unit

/-- A natural power of `awayUnit f` has value the image of `f ^ n` in `A[1/f]`. -/
@[simp]
theorem coe_awayUnit_zpow_natCast (f : A) (n : ℕ) :
    ((awayUnit f ^ (n : ℤ) : (Localization.Away f)ˣ) : Localization.Away f)
      = algebraMap A (Localization.Away f) (f ^ n) := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, awayUnit, IsUnit.unit_spec, map_pow]

/-- A fraction with denominator a power of `f` is cleared by multiplying by that power. -/
theorem mk_mul_algebraMap_pow (f x : A) (b : ℕ) :
    Localization.mk x ⟨f ^ b, Submonoid.pow_mem _ (Submonoid.mem_powers f) b⟩ *
      algebraMap A (Localization.Away f) (f ^ b) = algebraMap A (Localization.Away f) x := by
  rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

/-- An arbitrary integer power `f ^ k` is the fraction `f ^ a / f ^ b` for any natural `a` and `b`
with `(a : ℤ) = k + b`. -/
theorem coe_awayUnit_zpow_eq_mk (f : A) {k : ℤ} {a b : ℕ} (h : (a : ℤ) = k + b) :
    ((awayUnit f ^ k : (Localization.Away f)ˣ) : Localization.Away f)
      = Localization.mk (f ^ a) ⟨f ^ b, Submonoid.pow_mem _ (Submonoid.mem_powers f) b⟩ := by
  refine (Units.mul_left_inj (awayUnit f ^ (b : ℤ))).mp ?_
  rw [← Units.val_mul, ← zpow_add, ← h, coe_awayUnit_zpow_natCast, coe_awayUnit_zpow_natCast,
    mk_mul_algebraMap_pow]

/-- Multiplying `(y / f ^ j) * f ^ n` by `f ^ J` and `f ^ N`, with `j ≤ J` and `(a : ℤ) = n + N`,
gives the image of `y * f ^ (J - j) * f ^ a`. -/
theorem mk_mul_zpow_mul (f y : A) {j J a : ℕ} (hjJ : j ≤ J) {n : ℤ} {N : ℕ}
    (ha : (a : ℤ) = n + N) :
    Localization.mk y ⟨f ^ j, Submonoid.pow_mem _ (Submonoid.mem_powers f) j⟩
        * ((awayUnit f ^ n : (Localization.Away f)ˣ) : Localization.Away f)
        * algebraMap A (Localization.Away f) (f ^ J)
        * ((awayUnit f ^ (N : ℤ) : (Localization.Away f)ˣ) : Localization.Away f)
      = algebraMap A (Localization.Away f) (y * f ^ (J - j) * f ^ a) := by
  have hJ : f ^ J = f ^ j * f ^ (J - j) := by rw [← pow_add, Nat.add_sub_cancel' hjJ]
  calc Localization.mk y ⟨f ^ j, Submonoid.pow_mem _ (Submonoid.mem_powers f) j⟩
        * ((awayUnit f ^ n : (Localization.Away f)ˣ) : Localization.Away f)
        * algebraMap A (Localization.Away f) (f ^ J)
        * ((awayUnit f ^ (N : ℤ) : (Localization.Away f)ˣ) : Localization.Away f)
      = (Localization.mk y ⟨f ^ j, Submonoid.pow_mem _ (Submonoid.mem_powers f) j⟩
          * algebraMap A (Localization.Away f) (f ^ j))
        * algebraMap A (Localization.Away f) (f ^ (J - j))
        * (((awayUnit f ^ n : (Localization.Away f)ˣ) : Localization.Away f)
          * ((awayUnit f ^ (N : ℤ) : (Localization.Away f)ˣ) : Localization.Away f)) := by
        rw [hJ, map_mul]; ring
    _ = algebraMap A (Localization.Away f) (y * f ^ (J - j) * f ^ a) := by
        rw [mk_mul_algebraMap_pow, ← Units.val_mul, ← zpow_add, ← ha, coe_awayUnit_zpow_natCast,
          map_mul, map_mul]

/-- A fraction is its numerator times the inverse of its denominator. -/
theorem mk_eq_algebraMap_mul (f x : A) (s : Submonoid.powers f) :
    Localization.mk x s = algebraMap A (Localization.Away f) x * Localization.mk 1 s := by
  rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one]

/-! ### The degree parts of the localization -/

variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {f : A} {d : ℕ}

/-- The action of the degree-zero localization on the full localization is multiplication by the
value of the fraction. -/
theorem smul_eq_val_mul (c : Away 𝒜 f) (z : Localization.Away f) : c • z = c.val * z :=
  smul_eq_mul (val c) z

/-- The degree-`k * d` part of `A[1/f]` is the `A₍f₎`-submodule generated by `f ^ k`, for every
integer `k`. -/
theorem twistAway_eq_span_zpow (hf : f ∈ 𝒜 d) (k : ℤ) :
    twistAway 𝒜 f d (k * d) =
      Away 𝒜 f ∙ ((awayUnit f ^ k : (Localization.Away f)ˣ) : Localization.Away f) := by
  apply le_antisymm
  · rw [twistAway, Submodule.span_le]
    rintro z ⟨m, e, x, he, hx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    set M : ℕ := (-k - m).toNat with hM
    have hM' : (0 : ℤ) ≤ (m : ℤ) + M + k := by simp only [hM]; lia
    obtain ⟨j, hjz⟩ := Int.eq_ofNat_of_zero_le hM'
    have hxM : x * f ^ M ∈ 𝒜 (j • d) := by
      have hjd : j • d = e + M * d := by
        have h2 : ((j • d : ℕ) : ℤ) = ((e + M * d : ℕ) : ℤ) := by
          push_cast [smul_eq_mul] at he ⊢; rw [← hjz]; linarith [he]
        exact Nat.cast_injective h2
      rw [hjd]
      exact SetLike.mul_mem_graded hx (SetLike.pow_mem_graded M hf)
    refine ⟨Away.mk 𝒜 hf j (x * f ^ M) hxM, ?_⟩
    rw [smul_eq_val_mul, Away.val_mk,
      coe_awayUnit_zpow_eq_mk f (k := k) (a := j) (b := m + M) (by push_cast; lia),
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by push_cast; ring⟩
  · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ k + (-k).toNat by lia)
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      coe_awayUnit_zpow_eq_mk f (k := k) (a := a) (b := (-k).toNat) ha.symm]
    refine Submodule.subset_span ⟨(-k).toNat, a * d, _, ?_, SetLike.pow_mem_graded _ hf, rfl⟩
    push_cast
    rw [← ha]
    ring

/-! ### Independence of the powers -/

/-- A finite sum of homogeneous elements of pairwise distinct degrees vanishes only if every
summand vanishes. -/
theorem eq_zero_of_sum_eq_zero_of_injOn
    {ι : Type*} {s : Finset ι} {g : ι → ℕ} (hg : Set.InjOn g s) {w : ι → A}
    (hw : ∀ n ∈ s, w n ∈ 𝒜 (g n)) (h : ∑ n ∈ s, w n = 0) {n₀ : ι} (hn₀ : n₀ ∈ s) :
    w n₀ = 0 := by
  classical
  have key : GradedRing.proj 𝒜 (g n₀) (∑ n ∈ s, w n) = w n₀ := by
    rw [map_sum]
    refine (Finset.sum_eq_single_of_mem n₀ hn₀ fun b hb hne ↦ ?_).trans ?_
    · rw [GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_ne 𝒜 (hw b hb) fun hcon ↦ hne (hg hb hn₀ hcon)
    · rw [GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_same 𝒜 (hw n₀ hn₀)
  rw [h, map_zero] at key
  exact key.symm

/-- The terms of a finite sum `∑ c n * f ^ n` over the degree-zero localization become, after
multiplication by one power of `f`, the images of homogeneous elements of pairwise distinct
degrees. -/
private theorem exists_unit_mul_eq_algebraMap (hf : f ∈ 𝒜 d) (hd : d ≠ 0) (s : Finset ℤ)
    (c : ℤ → Away 𝒜 f) :
    ∃ (z : (Localization.Away f)ˣ) (w : ℤ → A) (g : ℤ → ℕ), Set.InjOn (fun n ↦ g n * d) s ∧
      ∀ n ∈ s, w n ∈ 𝒜 (g n * d) ∧
        c n • ((awayUnit f ^ n : (Localization.Away f)ˣ) : Localization.Away f) * z =
          algebraMap A (Localization.Away f) (w n) := by
  choose j x hx hmk using fun n : ℤ ↦ Away.mk_surjective 𝒜 hf (c n)
  simp only [smul_eq_mul] at hx
  let J : ℕ := s.sup j
  let N : ℕ := s.sup fun n ↦ (-n).toNat
  have hj (n) (hn : n ∈ s) : j n ≤ J := Finset.le_sup hn
  have hN (n) (hn : n ∈ s) : ((n + N).toNat : ℤ) = n + N := by
    have : (-n).toNat ≤ N := Finset.le_sup (f := fun n : ℤ ↦ (-n).toNat) hn
    lia
  refine ⟨awayUnit f ^ (J : ℤ) * awayUnit f ^ (N : ℤ),
    fun n ↦ x n * f ^ (J - j n) * f ^ (n + N).toNat, fun n ↦ J + (n + N).toNat, ?_, fun n hn ↦ ?_⟩
  · intro n hn n' hn' h
    have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd) h
    have := hN n hn
    have := hN n' hn'
    lia
  · constructor
    · have hdeg : j n * d + (J - j n) * d + (n + N).toNat * d = (J + (n + N).toNat) * d := by
        rw [← add_mul, ← add_mul, Nat.add_sub_cancel' (hj n hn)]
      rw [← hdeg]
      exact SetLike.mul_mem_graded (SetLike.mul_mem_graded (hx n) (SetLike.pow_mem_graded _ hf))
        (SetLike.pow_mem_graded _ hf)
    · rw [smul_eq_val_mul, ← hmk n, Away.val_mk, Units.val_mul, ← mul_assoc,
        coe_awayUnit_zpow_natCast f J]
      exact mk_mul_zpow_mul f (x n) (hj n hn) (hN n hn)

/-- The integer powers of a homogeneous element of nonzero degree are linearly independent over the
degree-zero localization. -/
@[ega "II 2.2.1" "partial"]
theorem linearIndependent_coe_awayUnit_zpow (hf : f ∈ 𝒜 d) (hd : d ≠ 0) :
    LinearIndependent (Away 𝒜 f)
      (fun k : ℤ ↦ ((awayUnit f ^ k : (Localization.Away f)ˣ) : Localization.Away f)) := by
  rw [linearIndependent_iff']
  intro s c hsum n₀ hn₀
  obtain ⟨z, w, g, hg, hw⟩ := exists_unit_mul_eq_algebraMap 𝒜 hf hd s c
  have hzero : algebraMap A (Localization.Away f) (∑ n ∈ s, w n) = 0 := by
    rw [map_sum, ← Finset.sum_congr rfl fun n hn ↦ (hw n hn).2, ← Finset.sum_mul, hsum, zero_mul]
  obtain ⟨⟨_, p, rfl⟩, hp⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ _).mp hzero
  rw [Finset.mul_sum] at hp
  have hw₀ : f ^ p * w n₀ = 0 := by
    refine eq_zero_of_sum_eq_zero_of_injOn 𝒜 (g := fun n ↦ p • d + g n * d) ?_
      (fun n hn ↦ SetLike.mul_mem_graded (SetLike.pow_mem_graded p hf) (hw n hn).1) hp hn₀
    exact fun n hn n' hn' h ↦ hg hn hn' (Nat.add_left_cancel h)
  have h₀ : algebraMap A (Localization.Away f) (w n₀) = 0 :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ _).mpr ⟨⟨_, p, rfl⟩, hw₀⟩
  rw [← (hw n₀ hn₀).2, Units.mul_left_eq_zero, smul_eq_val_mul, Units.mul_left_eq_zero] at h₀
  exact HomogeneousLocalization.val_injective _ (h₀.trans HomogeneousLocalization.val_zero.symm)

end DCAG.GradedLaurent
