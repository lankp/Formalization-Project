/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Preliminaries.CommutativeAlgebra.MvPolynomial.HypersurfaceDimension
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveChart.PrimeDehomogenization

import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Order
import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.HypersurfaceSmooth
import SchemeTheory.Varieties.JacobianCriterion

/-!
# The cubic surface of the determinantal partners

Away from a point $o$ of $\mathbf P^3$ both determinantal partners are the cubic surface
$Z \subseteq \mathbf P^3$ with equation $x_0^3 + x_1^3 + x_1 x_2^2$, the determinant of the matrix
which defines them.  In a characteristic other than two and three the surface $Z$ is integral, the
cone over a smooth plane cubic, and it is regular outside its vertex $o = (0 : 0 : 0 : 1)$.  These
facts are proved here for the coordinate rings of $Z$ on the charts $x_0 = 1$, $x_1 = 1$ and
$x_2 = 1$, which cover the complement of $o$.

## Main definitions

* `DCAG.DeterminantalPartners.cubic`: the polynomial $x_0^3 + x_1^3 + x_1 x_2^2$.
* `DCAG.DeterminantalPartners.cubicChart`: the equation of $Z$ on the chart $x_j = 1$.

## Main results

* `DCAG.DeterminantalPartners.prime_cubic`: the polynomial is irreducible.
* `DCAG.DeterminantalPartners.prime_cubicChart`: the coordinate rings are domains.
* `DCAG.DeterminantalPartners.ringKrullDim_cubicChart`: they have dimension two.
* `DCAG.DeterminantalPartners.isRegularLocalRing_cubicChart`: they are regular.

## Tags

cubic surface, cone, determinantal variety, Jacobian criterion
-/

public section

open MvPolynomial

namespace MvPolynomial

variable {R σ : Type*} [CommRing R] [IsDomain R]

/-- If a homogeneous polynomial is a product of two polynomials that are not constant, then both
factors have constant term zero. -/
theorem IsHomogeneous.constantCoeff_eq_zero_of_mul {d : ℕ} {f g : MvPolynomial σ R}
    (h : (f * g).IsHomogeneous d) (h0 : f * g ≠ 0) (hg : g.totalDegree ≠ 0) :
    constantCoeff g = 0 := by
  by_contra hc
  have h1 : (d : ℕ∞) ≤ ((f : MvPowerSeries σ R) * g).order := by
    refine MvPowerSeries.le_order fun e he ↦ ?_
    rw [← coe_mul, coeff_coe]
    exact h.coeff_eq_zero fun h2 ↦ he.ne (by rw [← h2])
  have h2 : (g : MvPowerSeries σ R).order = 0 := by
    by_contra h2
    rw [← ne_eq, MvPowerSeries.order_ne_zero_iff_constCoeff_eq_zero] at h2
    exact hc h2
  rw [MvPowerSeries.order_mul, h2, add_zero] at h1
  have hf : f ≠ 0 := left_ne_zero_of_mul h0
  obtain ⟨m, hm⟩ := ne_zero_iff.1 hf
  have h3 : d ≤ f.totalDegree := by
    have h4 := MvPowerSeries.order_le (f := (f : MvPowerSeries σ R)) (d := m) (by rwa [coeff_coe])
    refine (Nat.cast_le.1 (h1.trans h4)).trans ?_
    exact le_totalDegree (mem_support_iff.2 hm)
  have h5 := totalDegree_mul_of_isDomain hf (right_ne_zero_of_mul h0)
  rw [h.totalDegree h0] at h5
  lia

omit [IsDomain R] in
/-- The renaming of variables along an injective map preserves prime polynomials. -/
theorem prime_rename_of_injective {τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    {p : MvPolynomial σ R} (hp : Prime p) : Prime (rename f p) := by
  have h : rename f p = rename ((↑) : Set.range f → τ) (rename (Equiv.ofInjective f hf) p) :=
    (rename_rename (Equiv.ofInjective f hf) ((↑) : Set.range f → τ) p).symm
  rw [h, prime_rename_iff]
  exact (MulEquiv.prime_iff (renameEquiv R (Equiv.ofInjective f hf))).2 hp

end MvPolynomial

namespace DCAG.DeterminantalPartners

universe u

variable {k : Type u} [Field k]

variable (k) in
/-- The determinant $x_0^3 + x_1^3 + x_1 x_2^2$. -/
noncomputable abbrev cubic : MvPolynomial (Fin 3) k := X 0 ^ 3 + X 1 ^ 3 + X 1 * X 2 ^ 2

/-- If `n` is not zero in `k` and `n * f` lies in an ideal of the polynomial ring, then so does `f`.
-/
theorem mem_of_natCast_mul_mem {n m : ℕ} (hn : (n : k) ≠ 0) {p : Ideal (MvPolynomial (Fin m) k)}
    {f : MvPolynomial (Fin m) k} (h : (n : MvPolynomial (Fin m) k) * f ∈ p) : f ∈ p := by
  have h1 := Ideal.mul_mem_left p (C (n : k)⁻¹) h
  rwa [← mul_assoc, ← map_natCast (C (R := k) (σ := Fin m)), ← C_mul, inv_mul_cancel₀ hn, C_1,
    one_mul] at h1

/-- If $3 f^2 + g^2$ and $2 f g$ vanish, then so do $f$ and $g$. -/
theorem mem_and_mem_of_mem {n : ℕ} (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0)
    {p : Ideal (MvPolynomial (Fin n) k)} [hp : p.IsPrime] {f g : MvPolynomial (Fin n) k}
    (h₁ : 3 * f ^ 2 + g ^ 2 ∈ p) (h : 2 * (f * g) ∈ p) : f ∈ p ∧ g ∈ p := by
  rcases hp.mem_or_mem (mem_of_natCast_mul_mem (n := 2) (mod_cast h₂) h) with h | h
  · exact ⟨h, hp.mem_of_pow_mem 2 ((p.add_mem_iff_right
      (p.mul_mem_left _ (p.pow_mem_of_mem h 2 two_pos))).1 h₁)⟩
  · exact ⟨hp.mem_of_pow_mem 2 (mem_of_natCast_mul_mem (n := 3) (mod_cast h₃)
      ((p.add_mem_iff_left (p.pow_mem_of_mem h 2 two_pos)).1 h₁)), h⟩

/-- The partial derivatives of the cubic vanish simultaneously only at the origin. -/
theorem X_mem_of_pderiv_cubic_mem (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0)
    {p : Ideal (MvPolynomial (Fin 3) k)} [p.IsPrime] (hp : ∀ i, pderiv i (cubic k) ∈ p)
    (i : Fin 3) : X i ∈ p := by
  have h := mem_and_mem_of_mem h₂ h₃ (p := p) (f := X 1) (g := X 2)
    (by convert hp 1 using 1; simp [pderiv_X]) (by convert hp 2 using 1; simp [pderiv_X]; ring)
  have h0 : X 0 ∈ p := Ideal.IsPrime.mem_of_pow_mem ‹_› 2 (mem_of_natCast_mul_mem (n := 3)
    (mod_cast h₃) (by convert hp 0 using 1; simp [pderiv_X]))
  fin_cases i
  exacts [h0, h.1, h.2]

/-- The cubic is homogeneous of degree `3`. -/
theorem isHomogeneous_cubic : (cubic k).IsHomogeneous 3 :=
  (((isHomogeneous_X_pow _ _).add (isHomogeneous_X_pow _ _))).add
    ((isHomogeneous_X _ _).mul (isHomogeneous_X_pow _ _))

/-- The cubic is not zero. -/
theorem cubic_ne_zero : cubic k ≠ 0 := fun h ↦ by
  simpa using congrArg (eval ![(1 : k), 0, 0]) h

private theorem totalDegree_ne_zero {q : MvPolynomial (Fin 3) k} (hq : q ≠ 0) (hu : ¬ IsUnit q) :
    q.totalDegree ≠ 0 := by
  intro h
  rw [totalDegree_eq_zero_iff_eq_C] at h
  refine hu (h ▸ (isUnit_iff_ne_zero.2 fun h1 ↦ hq ?_).map C)
  rw [h, h1, map_zero]

/-- An ideal that contains the variables contains the polynomials without constant term. -/
private theorem ker_constantCoeff_le {p : Ideal (MvPolynomial (Fin 3) k)} (hX : ∀ i, X i ∈ p) :
    RingHom.ker (constantCoeff (R := k) (σ := Fin 3)) ≤ p := by
  intro q hq
  have hq : q ∈ idealOfVars (Fin 3) k ^ 1 := by
    refine (mem_pow_idealOfVars_iff' ..).2 fun x hx ↦ ?_
    rwa [(Finsupp.degree_eq_zero_iff x).1 (Nat.lt_one_iff.1 hx)]
  rw [pow_one] at hq
  refine (Ideal.span_le.2 ?_ : idealOfVars (Fin 3) k ≤ p) hq
  rintro _ ⟨i, rfl⟩
  exact hX i

/-- **The cubic $x_0^3 + x_1^3 + x_1 x_2^2$ is irreducible.**  If it were a product of two
polynomials which are not constant, then its partial derivatives would vanish at the common zeros of
the two factors, which form a closed subset of positive dimension. -/
theorem prime_cubic (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0) : Prime (cubic k) := by
  refine Irreducible.prime ⟨fun h ↦ ?_, fun g h hgh ↦ ?_⟩
  · simpa using h.map (constantCoeff (R := k) (σ := Fin 3))
  by_contra hu
  have hh := isHomogeneous_cubic (k := k)
  have h0 := cubic_ne_zero (k := k)
  rw [hgh] at hh h0
  have hg0 := (mul_comm g h ▸ hh).constantCoeff_eq_zero_of_mul (mul_comm g h ▸ h0)
    (totalDegree_ne_zero (left_ne_zero_of_mul h0) (not_or.mp hu).1)
  have hh0 := hh.constantCoeff_eq_zero_of_mul h0
    (totalDegree_ne_zero (right_ne_zero_of_mul h0) (not_or.mp hu).2)
  let m : Ideal (MvPolynomial (Fin 3) k) := RingHom.ker (constantCoeff (R := k) (σ := Fin 3))
  have hm : m.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨C c, constantCoeff_C _ c⟩
  obtain ⟨p, hp, hpm⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {g, h}) (J := m) (by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    exacts [hg0, hh0])
  have := hp.1.1
  have hgp : g ∈ p := hp.1.2 (Ideal.subset_span (.inl rfl))
  have hhp : h ∈ p := hp.1.2 (Ideal.subset_span (.inr rfl))
  have hmp : m ≤ p := ker_constantCoeff_le <| X_mem_of_pderiv_cubic_mem h₂ h₃ fun i ↦ by
    rw [hgh, Derivation.leibniz]
    exact add_mem (p.mul_mem_right _ hgp) (p.mul_mem_right _ hhp)
  have h1 : p.height ≤ 2 := by
    refine (Ideal.height_le_encard_of_mem_minimalPrimes_span hp).trans ?_
    exact Set.encard_insert_le _ _ |>.trans (by rw [Set.encard_singleton]; rfl)
  have h2 := DCAG.MvPolynomial.height_eq_natCard_of_isMaximal k (Fin 3) m
  rw [le_antisymm hmp hpm, Nat.card_fin] at h2
  rw [h2] at h1
  exact absurd h1 (by decide)

open DCAG.ProjectiveChart

variable (k) in
/-- The equation of the surface on the chart $x_j = 1$. -/
noncomputable abbrev cubicChart (j : Fin 3) : MvPolynomial (Fin 3) k :=
  dehomCoeff k j.castSucc (rename Fin.castSucc (cubic k))

/-- On the chart $x_0 = 1$, in the two other coordinates $u, v$, the equation is $1 + u^3 + u v^2$.
-/
theorem cubicChart_zero : cubicChart k 0 = 1 + X 0 ^ 3 + X 0 * X 1 ^ 2 := by
  simp only [cubicChart, map_add, map_mul, map_pow, rename_X]
  rw [show Fin.castSucc (1 : Fin 3) = Fin.succAbove (Fin.castSucc 0) 0 from rfl,
    show Fin.castSucc (2 : Fin 3) = Fin.succAbove (Fin.castSucc 0) 1 from rfl]
  simp only [dehomCoeff_X_self, dehomCoeff_X_succAbove, one_pow]

/-- On the chart $x_1 = 1$, in the two other coordinates $u, v$, the equation is $u^3 + 1 + v^2$. -/
theorem cubicChart_one : cubicChart k 1 = X 0 ^ 3 + 1 + X 1 ^ 2 := by
  simp only [cubicChart, map_add, map_mul, map_pow, rename_X]
  rw [show Fin.castSucc (0 : Fin 3) = Fin.succAbove (Fin.castSucc 1) 0 from rfl,
    show Fin.castSucc (2 : Fin 3) = Fin.succAbove (Fin.castSucc 1) 1 from rfl]
  simp only [dehomCoeff_X_self, dehomCoeff_X_succAbove, one_pow, one_mul]

/-- On the chart $x_2 = 1$, in the two other coordinates $u, v$, the equation is $u^3 + v^3 + v$. -/
theorem cubicChart_two : cubicChart k 2 = X 0 ^ 3 + X 1 ^ 3 + X 1 := by
  simp only [cubicChart, map_add, map_mul, map_pow, rename_X]
  rw [show Fin.castSucc (0 : Fin 3) = Fin.succAbove (Fin.castSucc 2) 0 from rfl,
    show Fin.castSucc (1 : Fin 3) = Fin.succAbove (Fin.castSucc 2) 1 from rfl]
  simp only [dehomCoeff_X_self, dehomCoeff_X_succAbove, one_pow, mul_one]

/-- The surface is integral on the chart $x_j = 1$. -/
theorem prime_cubicChart (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0) (j : Fin 3) :
    Prime (cubicChart k j) := by
  refine prime_dehomCoeff _ (d := 3) (isHomogeneous_cubic.rename_isHomogeneous)
    (prime_rename_of_injective (Fin.castSucc_injective _) (prime_cubic h₂ h₃)) ?_
  have h0 : rename (Fin.castSucc (n := 3)) (cubic k) ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ (Fin.castSucc_injective _))).2 cubic_ne_zero
  intro h
  have h1 := totalDegree_le_of_dvd_of_isDomain h (X_ne_zero _)
  rw [isHomogeneous_cubic.rename_isHomogeneous.totalDegree h0, totalDegree_X] at h1
  lia

/-- The surface has dimension two on the chart $x_j = 1$. -/
theorem ringKrullDim_cubicChart (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0) (j : Fin 3) :
    ringKrullDim (MvPolynomial (Fin 3) k ⧸ Ideal.span {cubicChart k j}) = 2 := by
  have h := prime_cubicChart h₂ h₃ j
  exact DCAG.MvPolynomial.ringKrullDim_quotient_span_singleton k (Fin 3) (n := 2) (by simp) _
    h.ne_zero h.not_isUnit

/-- The equation of the surface on the chart $x_j = 1$ and two of its partial derivatives have no
common zero. -/
private theorem one_mem_of_pderiv_mem (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0) (j : Fin 3)
    {p : Ideal (MvPolynomial (Fin 3) k)} [hp : p.IsPrime] (h0 : cubicChart k j ∈ p)
    (h1 : pderiv 0 (cubicChart k j) ∈ p) (h2 : pderiv 1 (cubicChart k j) ∈ p) : 1 ∈ p := by
  fin_cases j <;> simp only [Fin.reduceFinMk, Fin.zero_eta, cubicChart_zero, cubicChart_one,
    cubicChart_two] at h0 h1 h2
  · have h := mem_and_mem_of_mem h₂ h₃ (p := p) (f := X 0) (g := X 1)
      (by convert h1 using 1; simp [pderiv_X]) (by convert h2 using 1; simp [pderiv_X]; ring)
    have h3 := sub_mem h0 (p.mul_mem_right (X 0 ^ 2 + X 1 ^ 2) h.1)
    convert h3 using 1
    ring
  · have h : X 1 ∈ p := mem_of_natCast_mul_mem (n := 2) (mod_cast h₂)
      (by convert h2 using 1; simp [pderiv_X])
    have h' : X 0 ∈ p := hp.mem_of_pow_mem 2 (mem_of_natCast_mul_mem (n := 3) (mod_cast h₃)
      (by convert h1 using 1; simp [pderiv_X]))
    have h3 := sub_mem h0 (add_mem (p.mul_mem_right (X 0 ^ 2) h') (p.mul_mem_right (X 1) h))
    convert h3 using 1
    ring
  · have h' : X 0 ∈ p := hp.mem_of_pow_mem 2 (mem_of_natCast_mul_mem (n := 3) (mod_cast h₃)
      (by convert h1 using 1; simp [pderiv_X]))
    have h4 : 3 * X 1 ^ 2 + 1 ^ 2 ∈ p := by convert h2 using 1; simp [pderiv_X]
    refine (mem_and_mem_of_mem h₂ h₃ h4 ?_).2
    have h3 := sub_mem (sub_mem (p.mul_mem_left 3 h0) (p.mul_mem_right (3 * X 0 ^ 2) h'))
      (p.mul_mem_left (X 1) h4)
    convert h3 using 1
    ring

/-- **The surface is regular on the chart $x_j = 1$**, by the Jacobian criterion. -/
theorem isRegularLocalRing_cubicChart (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0) (j : Fin 3)
    (q : Ideal (MvPolynomial (Fin 3) k ⧸ Ideal.span {cubicChart k j})) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  by_contra hq
  have h (a : Fin 3) : pderiv a (cubicChart k j) ∈ q.comap (Ideal.Quotient.mk _) := by
    by_contra h
    exact hq (isRegularLocalRing_localization_of_pderiv_notMem _ a q h)
  have h0 : cubicChart k j ∈ q.comap (Ideal.Quotient.mk _) := by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
    exact zero_mem _
  have hp : (q.comap (Ideal.Quotient.mk _)).IsPrime := inferInstance
  generalize q.comap (Ideal.Quotient.mk (Ideal.span {cubicChart k j})) = p at *
  exact hp.ne_top ((Ideal.eq_top_iff_one p).2 (one_mem_of_pderiv_mem h₂ h₃ j h0 (h 0) (h 1)))

end DCAG.DeterminantalPartners
