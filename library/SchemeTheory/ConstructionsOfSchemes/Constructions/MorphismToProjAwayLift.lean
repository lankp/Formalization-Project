/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/MorphismToProjAwayLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# Ring maps out of the degree-zero localization `A_{(f)}`

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring and let `f ∈ 𝒜 d` with `d > 0`. A family of additive maps
`c n : 𝒜 (n * d) →+ P` that is multiplicative and sends `1` and `f` to `1` induces a ring map

  `A_{(f)} → P`,  `a / f ^ n ↦ c n a`,

on the localization `A_{(f)} = HomogeneousLocalization.Away 𝒜 f`.

## Main definitions

* `DCAG.MorphismToProj.HomogeneousRatios`: For `f` homogeneous of degree `d`, a family of additive
  maps `c n : 𝒜 (n
* `DCAG.MorphismToProj.HomogeneousRatios.lift`: The ring map `A_{(f)} →+* P`, `a / f ^ n ↦ c n a`,
  given by a family of homogeneous ratios.

## Main results

* `DCAG.MorphismToProj.HomogeneousRatios.lift_mk`: The value of `lift` on the fraction `a / f ^ n`
  is `c n a`.
* `DCAG.MorphismToProj.HomogeneousRatios.apply_pow`: The family sends `f ^ n` to `1`.
* `DCAG.MorphismToProj.HomogeneousRatios.apply_eq_of_mk_eq`: The value on `a` depends only on the
  fraction `a / f ^ n`.

## References

* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
-/

@[expose] public section

open HomogeneousLocalization

namespace DCAG.MorphismToProj

universe u v w

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]

/-! ### The degreewise data -/

/-- For `f` homogeneous of degree `d`, a family of additive maps `c n : 𝒜 (n * d) →+ P` that is
multiplicative and sends `1` and `f` to `1`. The value `c n a` is that of a ring map out of
`A_{(f)}` on the fraction `a / f ^ n`. -/
structure HomogeneousRatios (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ} {f : A} (hf : f ∈ 𝒜 d)
    (P : Type v) [CommRing P] where
  /-- The value of the fraction `a / f ^ n`, for `a` homogeneous of degree `n * d`. -/
  toFun : ∀ n : ℕ, 𝒜 (n * d) →+ P
  /-- The fraction `1 / f ^ 0` is the unit. -/
  map_one : ∀ a : 𝒜 (0 * d), (a : A) = 1 → toFun 0 a = 1
  /-- Fractions multiply: `(a / f ^ n) · (b / f ^ m) = a b / f ^ (n + m)`. -/
  map_mul : ∀ (n m : ℕ) (a : 𝒜 (n * d)) (b : 𝒜 (m * d)) (ab : 𝒜 ((n + m) * d)),
    (ab : A) = (a : A) * (b : A) → toFun (n + m) ab = toFun n a * toFun m b
  /-- The fraction `f / f` is the unit. -/
  map_den : ∀ a : 𝒜 (1 * d), (a : A) = f → toFun 1 a = 1

namespace HomogeneousRatios

variable {𝒜 : ℕ → σ} [GradedRing 𝒜] {d : ℕ} {f : A} {hf : f ∈ 𝒜 d}
  {P : Type v} [CommRing P]

/-- A power of `f` is homogeneous of degree `n * d`. -/
theorem pow_mem (hf : f ∈ 𝒜 d) (n : ℕ) : (f : A) ^ n ∈ 𝒜 (n * d) := by
  simpa [smul_eq_mul, Nat.mul_comm] using SetLike.pow_mem_graded n hf

variable (R : HomogeneousRatios 𝒜 hf P)

/-- The family sends `f ^ n` to `1`. -/
theorem apply_pow (n : ℕ) (a : 𝒜 (n * d)) (ha : (a : A) = f ^ n) :
    R.toFun n a = 1 := by
  induction n with
  | zero => exact R.map_one a (by simpa using ha)
  | succ k ih =>
      have hf1 : (f : A) ∈ 𝒜 (1 * d) := by simpa using hf
      rw [R.map_mul k 1 ⟨(f : A) ^ k, pow_mem hf k⟩ ⟨f, hf1⟩ a (by rw [ha]; ring),
        ih ⟨(f : A) ^ k, pow_mem hf k⟩ rfl, R.map_den ⟨f, hf1⟩ rfl, one_mul]

/-- Multiplication of the numerator by a power of `f` does not change the value. -/
theorem apply_pow_mul (i : ℕ) {n m : ℕ} (hm : i + n = m) (a : 𝒜 (n * d)) (b : 𝒜 (m * d))
    (hb : (b : A) = f ^ i * a) : R.toFun m b = R.toFun n a := by
  subst hm
  rw [R.map_mul i n ⟨f ^ i, pow_mem hf i⟩ a b hb, R.apply_pow i _ rfl, one_mul]

/-- The value on `a` depends only on the fraction `a / f ^ n`. -/
theorem apply_eq_of_mk_eq {n m : ℕ} (a : 𝒜 (n * d)) (b : 𝒜 (m * d))
    (h : Localization.mk (a : A) (⟨f ^ n, n, rfl⟩ : Submonoid.powers f) =
      Localization.mk (b : A) (⟨f ^ m, m, rfl⟩ : Submonoid.powers f)) :
    R.toFun n a = R.toFun m b := by
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h
  obtain ⟨⟨_, l, rfl⟩, h⟩ := h
  have h : f ^ (l + m) * (a : A) = f ^ (l + n) * b := by simpa only [pow_add, mul_assoc] using h
  have hmem : f ^ (l + m) * (a : A) ∈ 𝒜 ((l + m + n) * d) := by
    rw [add_mul]
    exact SetLike.mul_mem_graded (pow_mem hf _) a.2
  rw [← R.apply_pow_mul (l + m) rfl a ⟨_, hmem⟩ rfl,
    ← R.apply_pow_mul (l + n) (by ring) b ⟨_, hmem⟩ h]

/-! ### The lift -/

/-- An element of `A_{(f)}` is a fraction `a / f ^ n` with `a` homogeneous of degree `n * d`. -/
theorem exists_val_eq_mk (hf : f ∈ 𝒜 d) (z : Away 𝒜 f) : ∃ (n : ℕ) (a : 𝒜 (n * d)),
    z.val = Localization.mk (a : A) (⟨f ^ n, n, rfl⟩ : Submonoid.powers f) := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf z
  exact ⟨n, ⟨a, ha⟩, Away.val_mk ..⟩

/-- The value of the family on an element of `A_{(f)}`, written as a fraction. -/
noncomputable def liftFun (z : Away 𝒜 f) : P :=
  R.toFun _ (exists_val_eq_mk hf z).choose_spec.choose

/-- The value of `liftFun` on the fraction `a / f ^ n` is `c n a`. -/
theorem liftFun_eq {z : Away 𝒜 f} {n : ℕ} (a : 𝒜 (n * d))
    (h : z.val = Localization.mk (a : A) (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)) :
    R.liftFun z = R.toFun n a :=
  R.apply_eq_of_mk_eq _ _ ((exists_val_eq_mk hf z).choose_spec.choose_spec.symm.trans h)

/-- The ring map `A_{(f)} →+* P`, `a / f ^ n ↦ c n a`, given by a family of homogeneous ratios. -/
noncomputable def lift (_hd : 0 < d) : Away 𝒜 f →+* P where
  toFun := R.liftFun
  map_one' := by
    have h : (1 : A) ∈ 𝒜 (0 * d) := by simpa using SetLike.one_mem_graded 𝒜
    rw [R.liftFun_eq (n := 0) ⟨1, h⟩, R.map_one _ rfl]
    simp [← Localization.mk_one]
  map_zero' := by
    rw [R.liftFun_eq (n := 0) 0, map_zero]
    simp [Localization.mk_zero]
  map_mul' z w := by
    obtain ⟨n, a, ha⟩ := exists_val_eq_mk hf z
    obtain ⟨m, b, hb⟩ := exists_val_eq_mk hf w
    have h : (a : A) * b ∈ 𝒜 ((n + m) * d) := add_mul n m d ▸ SetLike.mul_mem_graded a.2 b.2
    rw [R.liftFun_eq a ha, R.liftFun_eq b hb, ← R.map_mul n m a b ⟨_, h⟩ rfl]
    refine R.liftFun_eq _ ?_
    rw [val_mul, ha, hb, Localization.mk_mul]
    exact congrArg _ (Subtype.ext (pow_add f n m).symm)
  map_add' z w := by
    obtain ⟨n, a, ha⟩ := exists_val_eq_mk hf z
    obtain ⟨m, b, hb⟩ := exists_val_eq_mk hf w
    have h₁ : f ^ n * (b : A) ∈ 𝒜 ((n + m) * d) :=
      add_mul n m d ▸ SetLike.mul_mem_graded (pow_mem hf n) b.2
    have h₂ : f ^ m * (a : A) ∈ 𝒜 ((n + m) * d) :=
      add_comm m n ▸ add_mul m n d ▸ SetLike.mul_mem_graded (pow_mem hf m) a.2
    rw [R.liftFun_eq a ha, R.liftFun_eq b hb, ← R.apply_pow_mul n rfl b ⟨_, h₁⟩ rfl,
      ← R.apply_pow_mul m (add_comm m n) a ⟨_, h₂⟩ rfl, add_comm, ← map_add]
    refine R.liftFun_eq _ ?_
    rw [val_add, ha, hb, Localization.add_mk]
    exact congrArg _ (Subtype.ext (by simp [pow_add, mul_comm]))

/-- The value of `lift` on the fraction `a / f ^ n` is `c n a`. -/
theorem lift_mk (hd : 0 < d) (n : ℕ) (x : A) (hx : x ∈ 𝒜 (n • d)) (a : 𝒜 (n * d))
    (ha : (a : A) = x) : R.lift hd (Away.mk 𝒜 hf n x hx) = R.toFun n a :=
  R.liftFun_eq a (by rw [Away.val_mk 𝒜 n hf x hx, ha])

end HomogeneousRatios

end DCAG.MorphismToProj
