/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/LaurentGradedPiece.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.Module.Localization.Exactness
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.ENatToNat
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Algebra.Module.GradedModule
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.GradedLocalizedModule
public import SchemeTheory.CohomologyOfSchemes.LaurentCharts
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist

/-!
# The basis of Laurent monomials of the sections of a twist

Let `s` be a set of indices.  The part of degree `d` of `R[T₀, …, Tₙ][1/∏_{i ∈ s} Tᵢ]` is a free
`R`-module on the Laurent monomials of degree `d` whose exponents outside `s` are nonnegative.

## Main definitions

* `DCAG.ProjectiveSpace.Cohomology.chartDenom`: the product `∏_{i ∈ s} Tᵢ`.
* `DCAG.ProjectiveSpace.Cohomology.laurentFrac`: a Laurent monomial as an element of the
  localization.
* `DCAG.ProjectiveSpace.Cohomology.twistSections`: the part of degree `d` of the localization.
* `DCAG.ProjectiveSpace.Cohomology.twistSectionsBasis`: its basis of Laurent monomials.
* `DCAG.ProjectiveSpace.Cohomology.twistChartEquivTwistSections`: the isomorphism with the free
  module on the exponents.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.laurentFrac_eq_mk`: a Laurent monomial as a fraction with
  denominator any large power of `∏_{i ∈ s} Tᵢ`.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
-/

@[expose] public noncomputable section

open Finsupp MvPolynomial
open AlgebraicGeometry.ProjectiveSpectrum.Proj (integerGrading)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The action of `ℕ` on `ℤ` by addition. -/
local instance instVAddNatIntLaurentGradedPiece : VAdd ℕ ℤ where
  vadd n z := (n : ℤ) + z

namespace DCAG.ProjectiveSpace.Cohomology

variable (R : Type u) [CommRing R] {n : ℕ}

/-! ### The grading of the polynomial ring, extended to `ℤ` -/

variable {R}

/-- The product of a homogeneous polynomial of degree `i` and an element of degree `j` of the
grading by `ℤ` has degree `i + j`. -/
instance instGradedSMulIntegerGradingMvPolynomial (R : Type u) [CommRing R] (n : ℕ) :
    SetLike.GradedSMul (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (integerGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) where
  smul_mem := by
    intro i j a b ha hb
    change a * b ∈ integerGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      ((i : ℤ) + j)
    rcases le_or_gt 0 j with hj | hj
    · have hb' : b ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R j.toNat := by
        simpa [integerGrading, hj] using hb
      have ht : (0 : ℤ) ≤ (i : ℤ) + j := by lia
      have heq : ((i : ℤ) + j).toNat = i + j.toNat := by lia
      simpa [integerGrading, ht, heq] using SetLike.mul_mem_graded ha hb'
    · have hb0 : b = 0 := by
        have : b ∈ (⊥ : Submodule ℤ (MvPolynomial (Fin (n + 1)) R)) := by
          simpa [integerGrading, not_le.2 hj] using hb
        simpa using this
      simp [hb0]

/-- For `0 ≤ j`, the elements of degree `j` of the grading by `ℤ` are the homogeneous polynomials of
degree `j`. -/
theorem mem_integerGrading_iff (R : Type u) [CommRing R] (n : ℕ) {j : ℤ} (hj : 0 ≤ j)
    (x : MvPolynomial (Fin (n + 1)) R) :
    x ∈ integerGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) j ↔
      x.IsHomogeneous j.toNat := by
  simp [integerGrading, hj]

/-- The part of negative degree of the grading by `ℤ` is zero. -/
theorem eq_zero_of_mem_integerGrading_neg (R : Type u) [CommRing R] (n : ℕ) {j : ℤ} (hj : j < 0)
    {x : MvPolynomial (Fin (n + 1)) R}
    (hx : x ∈ integerGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) j) : x = 0 := by
  have : x ∈ (⊥ : Submodule ℤ (MvPolynomial (Fin (n + 1)) R)) := by
    simpa [integerGrading, not_le.2 hj] using hx
  simpa using this

/-! ### The denominator of a chart and the exponent bookkeeping -/

variable (R)

/-- The product `∏_{i ∈ s} Tᵢ`. -/
def chartDenom (n : ℕ) (s : Finset (Fin (n + 1))) : MvPolynomial (Fin (n + 1)) R :=
  ∏ i ∈ s, MvPolynomial.X i

/-- The exponent vector of `(∏_{i ∈ s} Tᵢ) ^ N`. -/
def shiftExp (n : ℕ) (s : Finset (Fin (n + 1))) (N : ℕ) : Fin (n + 1) →₀ ℕ :=
  ∑ i ∈ s, Finsupp.single i N

variable {R}

/-- The exponent of `(∏_{i ∈ s} Tᵢ) ^ N` at an index is `N` inside `s` and `0` outside it. -/
@[simp]
theorem shiftExp_apply (n : ℕ) (s : Finset (Fin (n + 1))) (N : ℕ) (j : Fin (n + 1)) :
    shiftExp n s N j = if j ∈ s then N else 0 := by
  classical
  rw [shiftExp, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq' s j fun _ => N]

/-- The exponent of `(∏_{i ∈ s} Tᵢ) ^ (a + b)` is the sum of those of the two powers. -/
theorem shiftExp_add (n : ℕ) (s : Finset (Fin (n + 1))) (a b : ℕ) :
    shiftExp n s (a + b) = shiftExp n s a + shiftExp n s b := by
  classical
  refine Finsupp.ext fun j => ?_
  simp only [shiftExp_apply, Finsupp.add_apply]
  split <;> simp

/-- `(∏_{i ∈ s} Tᵢ) ^ N` is the monomial with exponent `N` at each `i ∈ s`. -/
theorem chartDenom_pow (n : ℕ) (s : Finset (Fin (n + 1))) (N : ℕ) :
    (chartDenom R n s) ^ N = MvPolynomial.monomial (shiftExp n s N) (1 : R) := by
  classical
  rw [chartDenom, ← Finset.prod_pow, shiftExp]
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]

/-- The product `∏_{i ∈ s} Tᵢ` is homogeneous of degree `#s`. -/
theorem chartDenom_mem_homogeneousSubmodule (n : ℕ) (s : Finset (Fin (n + 1))) :
    chartDenom R n s ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R s.card := by
  have h := SetLike.prod_mem_graded (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
    (fun _ : Fin (n + 1) => 1) (fun i => MvPolynomial.X i) (F := s)
    fun i _ => (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X R i)
  rw [← Finset.card_eq_sum_ones s] at h
  rw [chartDenom]
  exact h

variable (R)

/-- The element `(∏_{i ∈ s} Tᵢ) ^ N` of the submonoid of the powers of `∏_{i ∈ s} Tᵢ`. -/
abbrev chartPow (n : ℕ) (s : Finset (Fin (n + 1))) (N : ℕ) :
    Submonoid.powers (chartDenom R n s) :=
  ⟨chartDenom R n s ^ N, ⟨N, rfl⟩⟩

variable {R}

/-- The exponent of the numerator of the Laurent monomial `T ^ e` for the denominator `(∏_{i ∈ s}
Tᵢ) ^ N`; a negative entry is replaced by zero. -/
def numExp {n : ℕ} (s : Finset (Fin (n + 1))) (e : Fin (n + 1) → ℤ) (N : ℕ) :
    Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e i + (if i ∈ s then (N : ℤ) else 0)).toNat

/-- The entries of `numExp s e N`. -/
@[simp]
theorem numExp_apply {n : ℕ} (s : Finset (Fin (n + 1))) (e : Fin (n + 1) → ℤ) (N : ℕ)
    (i : Fin (n + 1)) : numExp s e N i = (e i + (if i ∈ s then (N : ℤ) else 0)).toNat := rfl

/-- If `e` is nonnegative outside `s` and `N` is large, the entries of `numExp s e N` are `e i + N`
for `i` in `s` and `e i` for the others. -/
theorem natCast_numExp_apply {n : ℕ} {s : Finset (Fin (n + 1))} {e : Fin (n + 1) → ℤ} {N : ℕ}
    (hout : ∀ i ∉ s, 0 ≤ e i) (hin : ∀ i ∈ s, 0 ≤ e i + N) (i : Fin (n + 1)) :
    ((numExp s e N i : ℕ) : ℤ) = e i + (if i ∈ s then (N : ℤ) else 0) := by
  classical
  rw [numExp_apply, Int.toNat_of_nonneg]
  by_cases hi : i ∈ s
  · simpa [hi] using hin i hi
  · simpa [hi] using hout i hi

/-- Raising the denominator by `k` translates the numerator's exponent vector by the exponent vector
of `(∏_{i ∈ s} Tᵢ) ^ k`. -/
theorem numExp_add {n : ℕ} {s : Finset (Fin (n + 1))} {e : Fin (n + 1) → ℤ} {N : ℕ}
    (hout : ∀ i ∉ s, 0 ≤ e i) (hin : ∀ i ∈ s, 0 ≤ e i + N) (k : ℕ) :
    numExp s e (N + k) = numExp s e N + shiftExp n s k := by
  classical
  refine Finsupp.ext fun i => ?_
  simp only [numExp_apply, Finsupp.add_apply, shiftExp_apply]
  by_cases hi : i ∈ s
  · have h := hin i hi
    simp only [hi, ite_true]
    lia
  · have h := hout i hi
    simp only [hi, ite_false]
    lia

/-- The degree of the numerator is `∑ i, e i + N * #s`. -/
theorem natCast_degree_numExp {n : ℕ} {s : Finset (Fin (n + 1))} {e : Fin (n + 1) → ℤ} {N : ℕ}
    (hout : ∀ i ∉ s, 0 ≤ e i) (hin : ∀ i ∈ s, 0 ≤ e i + N) :
    (((numExp s e N).degree : ℕ) : ℤ) = (∑ i, e i) + N * s.card := by
  classical
  rw [Finsupp.degree_eq_sum, Nat.cast_sum]
  rw [Finset.sum_congr rfl fun i _ => natCast_numExp_apply hout hin i]
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem Finset.univ s fun _ => (N : ℤ)]
  simp [Finset.univ_inter, Finset.sum_const, mul_comm]

/-- An integer `N` such that the entries `e i + N` for `i` in `s` are nonnegative. -/
def clearDen {n : ℕ} (s : Finset (Fin (n + 1))) (e : Fin (n + 1) → ℤ) : ℕ :=
  s.sup fun i => (-(e i)).toNat

/-- The entries `e i + clearDen s e` for `i` in `s` are nonnegative. -/
theorem le_add_clearDen {n : ℕ} (s : Finset (Fin (n + 1))) (e : Fin (n + 1) → ℤ) :
    ∀ i ∈ s, 0 ≤ e i + clearDen s e := by
  intro i hi
  have h : (-(e i)).toNat ≤ clearDen s e := Finset.le_sup (f := fun i => (-(e i)).toNat) hi
  have h' : -(e i) ≤ ((-(e i)).toNat : ℤ) := Int.self_le_toNat _
  lia

/-! ### Laurent monomials as elements of the localization -/

variable (R)

/-- The Laurent monomial `T ^ e` as an element of the localization `R[T₀, …, Tₙ][1/∏_{i ∈ s} Tᵢ]`.
-/
def laurentFrac (n : ℕ) (s : Finset (Fin (n + 1))) (e : Fin (n + 1) → ℤ) :
    LocalizedModule.Away (chartDenom R n s) (MvPolynomial (Fin (n + 1)) R) :=
  LocalizedModule.mk (MvPolynomial.monomial (numExp s e (clearDen s e)) (1 : R))
    (chartPow R n s (clearDen s e))

variable {R}

/-- Raising the denominator of the fraction representing a Laurent monomial does not change it. -/
theorem mk_monomial_numExp_add {n : ℕ} {s : Finset (Fin (n + 1))} {e : Fin (n + 1) → ℤ} {N : ℕ}
    (hout : ∀ i ∉ s, 0 ≤ e i) (hin : ∀ i ∈ s, 0 ≤ e i + N) (k : ℕ) :
    LocalizedModule.mk (MvPolynomial.monomial (numExp s e N) (1 : R)) (chartPow R n s N) =
      LocalizedModule.mk (MvPolynomial.monomial (numExp s e (N + k)) (1 : R))
        (chartPow R n s (N + k)) := by
  classical
  refine LocalizedModule.mk_eq.2 ⟨1, ?_⟩
  simp only [one_smul, Submonoid.smul_def, smul_eq_mul]
  rw [numExp_add hout hin k, chartDenom_pow, chartDenom_pow, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial]
  congr 1
  rw [shiftExp_add]
  abel_nf

/-- If `e` is nonnegative outside `s` and `N` is large, the Laurent monomial `T ^ e` is the fraction
with numerator `T ^ numExp s e N` and denominator `(∏_{i ∈ s} Tᵢ) ^ N`. -/
theorem laurentFrac_eq_mk {n : ℕ} {s : Finset (Fin (n + 1))} {e : Fin (n + 1) → ℤ} {N : ℕ}
    (hout : ∀ i ∉ s, 0 ≤ e i) (hin : ∀ i ∈ s, 0 ≤ e i + N) :
    laurentFrac R n s e =
      LocalizedModule.mk (MvPolynomial.monomial (numExp s e N) (1 : R)) (chartPow R n s N) := by
  have h₁ := mk_monomial_numExp_add (R := R) hout (le_add_clearDen s e)
    (max N (clearDen s e) - clearDen s e)
  have h₂ := mk_monomial_numExp_add (R := R) hout hin (max N (clearDen s e) - N)
  rw [Nat.add_sub_cancel' (le_max_right N (clearDen s e))] at h₁
  rw [Nat.add_sub_cancel' (le_max_left N (clearDen s e))] at h₂
  rw [laurentFrac, h₁, h₂]

/-- A scalar multiple of a Laurent monomial as a fraction with denominator `(∏_{i ∈ s} Tᵢ) ^ N`. -/
private theorem smul_laurentFrac_eq_mk {n : ℕ} {s : Finset (Fin (n + 1))} {e : Fin (n + 1) → ℤ}
    {N : ℕ} (hout : ∀ i ∉ s, 0 ≤ e i) (hin : ∀ i ∈ s, 0 ≤ e i + N) (c : R) :
    c • laurentFrac R n s e =
      LocalizedModule.mk (MvPolynomial.monomial (numExp s e N) c) (chartPow R n s N) := by
  rw [laurentFrac_eq_mk (R := R) hout hin, LocalizedModule.smul'_mk, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.C_mul_monomial, mul_one]

/-! ### The sections of a twist over a chart, as an `R`-submodule -/

variable (R)

/-- The part of degree `d` of `R[T₀, …, Tₙ][1/∏_{i ∈ s} Tᵢ]`, as an `R`-submodule. -/
def twistSections (n : ℕ) (d : ℤ) (s : Finset (Fin (n + 1))) :
    Submodule R (LocalizedModule.Away (chartDenom R n s) (MvPolynomial (Fin (n + 1)) R)) where
  carrier := DCAG.GradedLocalization.gradedPiece
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
    (integerGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) (chartDenom R n s) d
  add_mem' ha hb := add_mem ha hb
  zero_mem' := zero_mem _
  smul_mem' := by
    intro c y hy
    obtain ⟨N, x, hx, rfl⟩ := (DCAG.GradedLocalization.mem_gradedPiece_iff
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (integerGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
      (chartDenom_mem_homogeneousSubmodule n s) d _).1 hy
    rw [LocalizedModule.smul'_mk]
    refine DCAG.GradedLocalization.mk_mem_gradedPiece _ _
      (chartDenom_mem_homogeneousSubmodule n s) ?_
    rcases le_or_gt 0 (d + N • (s.card : ℤ)) with hj | hj
    · rw [mem_integerGrading_iff R n hj] at hx ⊢
      rw [MvPolynomial.smul_eq_C_mul]
      exact hx.C_mul c
    · rw [eq_zero_of_mem_integerGrading_neg R n hj hx, smul_zero]
      exact zero_mem _

variable {R}

/-- The elements of `twistSections R n d s` are those of the part of degree `d` of the localization.
-/
@[simp]
theorem mem_twistSections {n : ℕ} {d : ℤ} {s : Finset (Fin (n + 1))}
    {y : LocalizedModule.Away (chartDenom R n s) (MvPolynomial (Fin (n + 1)) R)} :
    y ∈ twistSections R n d s ↔
      y ∈ DCAG.GradedLocalization.gradedPiece
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (integerGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
        (chartDenom R n s) d :=
  Iff.rfl

/-- A Laurent monomial of degree `d` whose exponents outside `s` are nonnegative is in the part of
degree `d` of the localization. -/
theorem laurentFrac_mem_twistSections {n : ℕ} {d : ℤ} {s : Finset (Fin (n + 1))}
    {e : Fin (n + 1) → ℤ} (he : e ∈ laurentMonomials n d (↑s : Set (Fin (n + 1)))) :
    laurentFrac R n s e ∈ twistSections R n d s := by
  obtain ⟨hsum, hout⟩ := he
  have hout' : ∀ i ∉ s, 0 ≤ e i := fun i hi => hout i (by simpa using hi)
  have hin := le_add_clearDen s e
  set N := clearDen s e with hN
  rw [laurentFrac_eq_mk (R := R) hout' hin]
  refine DCAG.GradedLocalization.mk_mem_gradedPiece _ _
    (chartDenom_mem_homogeneousSubmodule n s) ?_
  have hdeg : (((numExp s e N).degree : ℕ) : ℤ) = d + N • (s.card : ℤ) := by
    rw [natCast_degree_numExp hout' hin, hsum, nsmul_eq_mul]
  have hnn : (0 : ℤ) ≤ d + N • (s.card : ℤ) := hdeg ▸ Int.natCast_nonneg _
  rw [mem_integerGrading_iff R n hnn]
  exact MvPolynomial.isHomogeneous_monomial 1 (by lia)

/-! ### The monomial basis -/

/-- If `N` is large, a Laurent monomial is determined by its numerator. -/
theorem numExp_injective {n : ℕ} {s : Finset (Fin (n + 1))} {N : ℕ}
    {e e' : Fin (n + 1) → ℤ} (hout : ∀ i ∉ s, 0 ≤ e i) (hin : ∀ i ∈ s, 0 ≤ e i + N)
    (hout' : ∀ i ∉ s, 0 ≤ e' i) (hin' : ∀ i ∈ s, 0 ≤ e' i + N)
    (h : numExp s e N = numExp s e' N) : e = e' := by
  funext i
  have h₁ := natCast_numExp_apply hout hin i
  have h₂ := natCast_numExp_apply hout' hin' i
  rw [h] at h₁
  lia

/-- Every monomial of degree `d + N · #s` is the numerator of a Laurent monomial of degree `d` over
the denominator `(∏_{i ∈ s} Tᵢ) ^ N`. -/
private theorem exists_numExp_eq {n : ℕ} {d : ℤ} {s : Finset (Fin (n + 1))} {N : ℕ}
    (m : Fin (n + 1) →₀ ℕ) (hm : (m.degree : ℤ) = d + N * s.card) :
    ∃ e ∈ laurentMonomials n d (↑s : Set (Fin (n + 1))),
      (∀ i ∈ s, 0 ≤ e i + N) ∧ numExp s e N = m := by
  classical
  refine ⟨fun i => (m i : ℤ) - (if i ∈ s then (N : ℤ) else 0), ⟨?_, fun i hi => ?_⟩,
    fun i hi => ?_, Finsupp.ext fun i => ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_ite_mem Finset.univ s fun _ => (N : ℤ),
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, ← Finsupp.degree_eq_sum,
      hm]
    ring
  · simp [show i ∉ s by simpa using hi]
  · simp [hi]
  · simp

/-- The Laurent monomials of degree `d` span the part of degree `d` of the localization. -/
theorem twistSections_le_span_laurentFrac (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s : Finset (Fin (n + 1))) :
    twistSections R n d s ≤ Submodule.span R
      (Set.range fun e : laurentMonomials n d (↑s : Set (Fin (n + 1))) =>
        laurentFrac R n s e.1) := by
  classical
  intro y hy
  obtain ⟨N, x, hx, rfl⟩ := (DCAG.GradedLocalization.mem_gradedPiece_iff _ _
    (chartDenom_mem_homogeneousSubmodule n s) d _).1 hy
  rcases lt_or_ge (d + N • (s.card : ℤ)) 0 with hj | hj
  · rw [eq_zero_of_mem_integerGrading_neg R n hj hx, LocalizedModule.zero_mk]
    exact zero_mem _
  rw [mem_integerGrading_iff R n hj] at hx
  rw [MvPolynomial.as_sum x, ← LocalizedModule.sum_mk]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hdeg : (m.degree : ℤ) = d + N * s.card := by
    rw [Finsupp.degree_eq_weight_one]
    rw [show Finsupp.weight (fun _ => 1) m = _ from hx (MvPolynomial.mem_support_iff.1 hm)]
    rw [Int.toNat_of_nonneg hj, nsmul_eq_mul]
  obtain ⟨e, he, hin, hnum⟩ := exists_numExp_eq m hdeg
  have h := smul_laurentFrac_eq_mk (fun i hi => he.2 i (by simpa using hi)) hin (x.coeff m)
  rw [hnum] at h
  exact h ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e, he⟩, rfl⟩)

/-- The degree-`d` Laurent monomials are linearly independent. -/
theorem linearIndependent_laurentFrac (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s : Finset (Fin (n + 1))) :
    LinearIndependent R fun e : laurentMonomials n d (↑s : Set (Fin (n + 1))) =>
      laurentFrac R n s e.1 := by
  classical
  rw [linearIndependent_iff']
  intro t c hsum e₀ he₀
  set N := t.sup fun e => clearDen s e.1 with hN
  have hin : ∀ e ∈ t, ∀ i ∈ s, 0 ≤ (e : Fin (n + 1) → ℤ) i + N := by
    intro e he i hi
    have h₁ := le_add_clearDen s (e : Fin (n + 1) → ℤ) i hi
    have h₂ : clearDen s (e : Fin (n + 1) → ℤ) ≤ N :=
      Finset.le_sup (f := fun e : laurentMonomials n d (↑s : Set (Fin (n + 1))) =>
        clearDen s e.1) he
    lia
  have hout : ∀ e ∈ t, ∀ i ∉ s, 0 ≤ (e : Fin (n + 1) → ℤ) i :=
    fun e _ i hi => e.2.2 i (by simpa using hi)
  -- the combination, over the common denominator `(∏ i ∈ s, Tᵢ) ^ N`
  have hcomb : LocalizedModule.mk
      (∑ e ∈ t, MvPolynomial.monomial (numExp s (e : Fin (n + 1) → ℤ) N) (c e))
      (chartPow R n s N) = 0 := by
    rw [← LocalizedModule.sum_mk, ← hsum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [smul_laurentFrac_eq_mk (hout e he) (hin e he)]
  obtain ⟨k, hk⟩ := LocalizedModule.exists_pow_smul_eq_zero_of_mk_eq_zero hcomb
  have h := congrArg (fun p : MvPolynomial (Fin (n + 1)) R => p.coeff
    (shiftExp n s k + numExp s (e₀ : Fin (n + 1) → ℤ) N)) hk
  rw [smul_eq_mul, chartDenom_pow, MvPolynomial.coeff_monomial_mul, one_mul,
    MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    Finset.sum_eq_single_of_mem e₀ he₀ fun e he hne => ?_, MvPolynomial.coeff_monomial,
    ite_eq_left rfl] at h
  · exact h
  · rw [MvPolynomial.coeff_monomial, ite_eq_right fun h => hne (Subtype.ext
      (numExp_injective (hout e he) (hin e he) (hout e₀ he₀) (hin e₀ he₀) h))]

/-- The basis of Laurent monomials of the part of degree `d` of `R[T₀, …, Tₙ][1/∏_{i ∈ s} Tᵢ]`. -/
def twistSectionsBasis (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (s : Finset (Fin (n + 1))) :
    Module.Basis (laurentMonomials n d (↑s : Set (Fin (n + 1)))) R (twistSections R n d s) :=
  Module.Basis.mk
    (v := fun e => ⟨laurentFrac R n s e.1, laurentFrac_mem_twistSections e.2⟩)
    ((linearIndependent_laurentFrac R n d s).of_comp (twistSections R n d s).subtype)
    (by
      have hgen : ∀ z ∈ Set.range fun e : laurentMonomials n d (↑s : Set (Fin (n + 1))) =>
          laurentFrac R n s e.1, z ∈ twistSections R n d s := by
        rintro z ⟨e, rfl⟩
        exact laurentFrac_mem_twistSections e.2
      have key : Submodule.map (twistSections R n d s).subtype
          (Submodule.span R (Set.range
            fun e : laurentMonomials n d (↑s : Set (Fin (n + 1))) =>
              (⟨laurentFrac R n s e.1,
                laurentFrac_mem_twistSections e.2⟩ : twistSections R n d s))) =
          twistSections R n d s := by
        rw [Submodule.map_span, ← Set.range_comp]
        exact le_antisymm (Submodule.span_le.2 hgen) (twistSections_le_span_laurentFrac R n d s)
      have htop : Submodule.map (twistSections R n d s).subtype
          (Submodule.span R (Set.range
            fun e : laurentMonomials n d (↑s : Set (Fin (n + 1))) =>
              (⟨laurentFrac R n s e.1,
                laurentFrac_mem_twistSections e.2⟩ : twistSections R n d s))) =
          Submodule.map (twistSections R n d s).subtype ⊤ := by
        rw [key, Submodule.map_subtype_top]
      rw [Submodule.map_injective_of_injective
        (twistSections R n d s).injective_subtype htop])

/-- The free `R`-module on the Laurent monomials of degree `d` whose exponents outside `s` are
nonnegative is the part of degree `d` of `R[T₀, …, Tₙ][1/∏_{i ∈ s} Tᵢ]`. -/
def twistChartEquivTwistSections (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s : Finset (Fin (n + 1))) :
    twistChart R n d (↑s : Set (Fin (n + 1))) ≃ₗ[R] twistSections R n d s :=
  (Finsupp.supportedEquivFinsupp (laurentMonomials n d (↑s : Set (Fin (n + 1))))).trans
    (twistSectionsBasis R n d s).repr.symm

end DCAG.ProjectiveSpace.Cohomology

end
