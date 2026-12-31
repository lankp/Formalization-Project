/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Blowup/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The affine blowup algebra as a quotient of a polynomial ring

## Main results

* `Ideal.range_eq_affineBlowup_and_ker_eq_saturation`: let `I = (a, bᵢ : i ∈ ι)` be an ideal of `R`.
  The affine blowup algebra `R[I/a]` is the quotient of `R[xᵢ]` by the ideal of the `f` with
  `aⁿ f ∈ (a xᵢ - bᵢ : i ∈ ι)` for some `n`.

## References

* [Stacks Project, Tag 0G8S](https://stacks.math.columbia.edu/tag/0G8S)
-/

@[expose] public section

namespace DCAG.Blowup.PolynomialPresentation

open MvPolynomial

section Congruence

variable {R : Type*} [CommRing R] {ι : Type*} {a : R} {b : ι → R} {I : Ideal R}
  {f : MvPolynomial ι R} {g : R} {d : ℕ}

/-- Multiplying a congruence `aᵈ f ≡ g (mod a xᵢ - bᵢ)` by `aᵏ` gives `a^{k+d} f ≡ aᵏ g`. -/
private theorem C_pow_add_mul_sub_C_mem_span_of_mem_span (k : ℕ)
    (h : C a ^ d * f - C g ∈ Ideal.span (Set.range fun i ↦ C a * X i - C (b i))) :
    C a ^ (k + d) * f - C (a ^ k * g) ∈ Ideal.span (Set.range fun i ↦ C a * X i - C (b i)) := by
  have key : C a ^ (k + d) * f - C (a ^ k * g) = C a ^ k * (C a ^ d * f - C g) := by
    rw [map_mul, map_pow]; ring
  rw [key]
  exact Ideal.mul_mem_left _ _ h

/-- A congruence `aᵈ f ≡ g (mod a xᵢ - bᵢ)` with `g ∈ Iᵈ` can be raised to any higher power of
`a`, by multiplying it by `a^{e-d}`. -/
private theorem exists_mem_pow_and_C_pow_mul_sub_C_mem_span_of_le (ha : a ∈ I) {e : ℕ}
    (hde : d ≤ e) (hg : g ∈ I ^ d)
    (h : C a ^ d * f - C g ∈ Ideal.span (Set.range fun i ↦ C a * X i - C (b i))) :
    ∃ g' ∈ I ^ e, C a ^ e * f - C g' ∈ Ideal.span (Set.range fun i ↦ C a * X i - C (b i)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hde
  exact ⟨a ^ k * g, pow_add I k d ▸ Ideal.mul_mem_mul (Ideal.pow_mem_pow ha k) hg,
    C_pow_add_mul_sub_C_mem_span_of_mem_span k h⟩

/-- Let `a ∈ I` and `bᵢ ∈ I`. For every polynomial `f` there are `d` and `g ∈ I ^ d` with
`a ^ d f - g ∈ (a xᵢ - bᵢ : i ∈ ι)`. -/
private theorem exists_mem_pow_and_C_pow_mul_sub_C_mem_span (ha : a ∈ I) (hb : ∀ i, b i ∈ I)
    (f : MvPolynomial ι R) :
    ∃ d : ℕ, ∃ g ∈ I ^ d,
      C a ^ d * f - C g ∈ Ideal.span (Set.range fun i ↦ C a * X i - C (b i)) := by
  induction f using MvPolynomial.induction_on with
  | C r => exact ⟨0, r, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨d₁, g₁, hg₁, h₁⟩ := hp
    obtain ⟨d₂, g₂, hg₂, h₂⟩ := hq
    obtain ⟨g₁, hg₁, h₁⟩ :=
      exists_mem_pow_and_C_pow_mul_sub_C_mem_span_of_le ha (le_max_left d₁ d₂) hg₁ h₁
    obtain ⟨g₂, hg₂, h₂⟩ :=
      exists_mem_pow_and_C_pow_mul_sub_C_mem_span_of_le ha (le_max_right d₁ d₂) hg₂ h₂
    refine ⟨max d₁ d₂, g₁ + g₂, add_mem hg₁ hg₂, ?_⟩
    have key : C a ^ max d₁ d₂ * (p + q) - C (g₁ + g₂)
        = C a ^ max d₁ d₂ * p - C g₁ + (C a ^ max d₁ d₂ * q - C g₂) := by rw [map_add]; ring
    rw [key]
    exact add_mem h₁ h₂
  | mul_X p i hp =>
    obtain ⟨d, g, hg, h⟩ := hp
    refine ⟨d + 1, g * b i, by rw [pow_succ]; exact Ideal.mul_mem_mul hg (hb i), ?_⟩
    have key : C a ^ (d + 1) * (p * X i) - C (g * b i)
        = C a ^ d * p * (C a * X i - C (b i)) + (C a ^ d * p - C g) * C (b i) := by
      rw [map_mul]; ring
    rw [key]
    exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
      (Ideal.mul_mem_right _ _ h)

/-- A congruence `aᵈ f ≡ g` whose constant is killed by `aᴺ` says that `a^{N+d} f` is itself a
relation. -/
private theorem smul_mem_span_of_mul_eq_zero {N : ℕ}
    (h : C a ^ d * f - C g ∈ Ideal.span (Set.range fun i ↦ C a * X i - C (b i)))
    (hN : a ^ N * g = 0) :
    a ^ (N + d) • f ∈ Ideal.span (Set.range fun i ↦ C a * X i - C (b i)) := by
  have hm := C_pow_add_mul_sub_C_mem_span_of_mem_span N h
  rwa [hN, map_zero, sub_zero, ← map_pow, ← MvPolynomial.smul_eq_C_mul] at hm

end Congruence

section Localization

variable {R : Type*} [CommRing R] {ι : Type*} {Rₐ : Type*} [CommRing Rₐ] [Algebra R Rₐ]
  {a : R} {b : ι → R} (φ : MvPolynomial ι R →ₐ[R] Rₐ)
  (hφ : ∀ i, φ (X i) * algebraMap R Rₐ a = algebraMap R Rₐ (b i))

include hφ

/-- The relations `a xᵢ - bᵢ` are in the kernel of `φ`. -/
private theorem span_le_ker : Ideal.span (Set.range fun i ↦ C a * X i - C (b i)) ≤
    RingHom.ker (φ : MvPolynomial ι R →+* Rₐ) := by
  rw [Ideal.span_le]
  rintro p ⟨i, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.coe_coe, map_sub, map_mul,
    MvPolynomial.algHom_C, mul_comm (algebraMap R Rₐ a), hφ i, sub_self]

/-- A congruence `aᵈ f ≡ g (mod a xᵢ - bᵢ)` read in `Rₐ`, where the relations die: the fraction
`φ f` is `g/aᵈ`. -/
private theorem apply_mul_pow_eq_algebraMap {f : MvPolynomial ι R} {g : R} {d : ℕ}
    (h : C a ^ d * f - C g ∈ Ideal.span (Set.range fun i ↦ C a * X i - C (b i))) :
    φ f * algebraMap R Rₐ a ^ d = algebraMap R Rₐ g := by
  have h0 : φ (C a ^ d * f - C g) = 0 := span_le_ker φ hφ h
  rw [map_sub, map_mul, map_pow, MvPolynomial.algHom_C, MvPolynomial.algHom_C, sub_eq_zero] at h0
  rw [mul_comm]
  exact h0

/-- Every element of `I = (a, bᵢ)`, divided by `a`, is in the range of `φ`. -/
private theorem exists_apply_mul_eq_algebraMap_of_mem {x : R}
    (hx : x ∈ Ideal.span (insert a (Set.range b))) :
    ∃ f : MvPolynomial ι R, φ f * algebraMap R Rₐ a = algebraMap R Rₐ x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain rfl | ⟨i, rfl⟩ := hx
    · exact ⟨1, by simp⟩
    · exact ⟨X i, hφ i⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f₁, h₁⟩ := hx
    obtain ⟨f₂, h₂⟩ := hy
    exact ⟨f₁ + f₂, by rw [map_add, add_mul, h₁, h₂, map_add]⟩
  | smul r x _ hx =>
    obtain ⟨f, h⟩ := hx
    exact ⟨C r * f, by rw [map_mul, MvPolynomial.algHom_C, mul_assoc, h, smul_eq_mul, map_mul]⟩

/-- Every element of `Iⁿ`, divided by `aⁿ`, is in the range of `φ`: an element of `Iⁿ` is a sum
of products of `n` elements of `I`, and each factor contributes one power of `a`. -/
private theorem exists_apply_mul_pow_eq_algebraMap_of_mem_pow (n : ℕ) :
    ∀ x ∈ Ideal.span (insert a (Set.range b)) ^ n,
      ∃ f : MvPolynomial ι R, φ f * algebraMap R Rₐ a ^ n = algebraMap R Rₐ x := by
  induction n with
  | zero => exact fun x _ ↦ ⟨C x, by simp [MvPolynomial.algHom_C]⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun y hy z hz ↦ ?_) fun y z hy hz ↦ ?_
    · obtain ⟨f₁, h₁⟩ := ih y hy
      obtain ⟨f₂, h₂⟩ := exists_apply_mul_eq_algebraMap_of_mem φ hφ hz
      exact ⟨f₁ * f₂, by rw [map_mul, map_mul, ← h₁, ← h₂, pow_succ]; ring⟩
    · obtain ⟨f₁, h₁⟩ := hy
      obtain ⟨f₂, h₂⟩ := hz
      exact ⟨f₁ + f₂, by rw [map_add, add_mul, h₁, h₂, map_add]⟩

end Localization

end DCAG.Blowup.PolynomialPresentation

open DCAG.Blowup.PolynomialPresentation in
open MvPolynomial in
/-- Let `I = (a, bᵢ : i ∈ ι)` be an ideal of `R`, and `φ : R[xᵢ : i ∈ ι] → R_a` the map with
`φ xᵢ = bᵢ/a`. The range of `φ` is the affine blowup algebra `R[I/a] = {x/aⁿ : x ∈ Iⁿ}`, and
`φ f = 0` if and only if `aⁿ f ∈ (a xᵢ - bᵢ : i ∈ ι)` for some `n`. -/
@[stacks 0G8S]
theorem Ideal.range_eq_affineBlowup_and_ker_eq_saturation
    {R : Type*} [CommRing R] {ι : Type*} {Rₐ : Type*} [CommRing Rₐ] [Algebra R Rₐ]
    {a : R} {b : ι → R} {I : Ideal R} [IsLocalization.Away a Rₐ]
    (hI : I = Ideal.span (insert a (Set.range b)))
    (φ : MvPolynomial ι R →ₐ[R] Rₐ)
    (hφ : ∀ i, φ (X i) * algebraMap R Rₐ a = algebraMap R Rₐ (b i)) :
    Set.range φ =
        {y : Rₐ | ∃ n : ℕ, ∃ x ∈ I ^ n, y * algebraMap R Rₐ a ^ n = algebraMap R Rₐ x} ∧
      ∀ f : MvPolynomial ι R, φ f = 0 ↔
        ∃ n : ℕ, a ^ n • f ∈ Ideal.span (Set.range fun i ↦ C a * X i - C (b i)) := by
  subst hI
  have ha : a ∈ Ideal.span (insert a (Set.range b)) := Ideal.subset_span (Set.mem_insert _ _)
  have hb : ∀ i, b i ∈ Ideal.span (insert a (Set.range b)) := fun i ↦
    Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hA : IsUnit (algebraMap R Rₐ a) := IsLocalization.Away.algebraMap_isUnit a
  refine ⟨Set.ext fun y ↦ ⟨?_, ?_⟩, fun f ↦ ⟨fun hf ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩⟩
  · rintro ⟨f, rfl⟩
    obtain ⟨d, g, hg, h⟩ := exists_mem_pow_and_C_pow_mul_sub_C_mem_span ha hb f
    exact ⟨d, g, hg, apply_mul_pow_eq_algebraMap φ hφ h⟩
  · rintro ⟨n, x, hx, hy⟩
    obtain ⟨f, hf⟩ := exists_apply_mul_pow_eq_algebraMap_of_mem_pow φ hφ n x hx
    exact ⟨f, (hA.pow n).mul_right_cancel (hf.trans hy.symm)⟩
  · obtain ⟨d, g, -, h⟩ := exists_mem_pow_and_C_pow_mul_sub_C_mem_span ha hb f
    have hg : algebraMap R Rₐ g = 0 := by
      rw [← apply_mul_pow_eq_algebraMap φ hφ h, hf, zero_mul]
    obtain ⟨N, hN⟩ := IsLocalization.Away.exists_of_eq (x := a) (hg.trans (map_zero _).symm)
    exact ⟨N + d, smul_mem_span_of_mul_eq_zero h (by simpa using hN)⟩
  · have h0 : φ (a ^ n • f) = 0 := span_le_ker φ hφ hn
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.algHom_C, map_pow] at h0
    exact ((hA.pow n).mul_right_eq_zero).1 h0
