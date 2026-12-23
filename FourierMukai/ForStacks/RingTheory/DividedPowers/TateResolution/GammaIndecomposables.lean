/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.Algebra.DGA.ZerothHomologyModule
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.GammaDerivationDifferential
import FourierMukai.Tags.Attribute
import StacksFrontier.RingTheory.DividedPowers.TateResolution.DegreeZeroStage

/-!
# The Γ-indecomposables of a graded divided power polynomial algebra, in coordinates

Let `A = P⟨X⟩` be a graded divided power polynomial algebra over a commutative ring `P`
(AxiomMath's `DividedPowers.TateResolution.GradedDividedPowerPolynomial`) with a differential `d`
compatible with the divided powers.  [Avr98, Construction 6.2.5] attaches to it the ideal `J` of
`P`, kernel of `P → S = H₀(P⟨X⟩)`, the submodule $P+JX+PX^{(\geqslant 2)}$ of `P⟨X⟩` spanned by
the constants, the multiples of the variables by `J` and the decomposable normal Γ-monomials, and
the quotient of `P⟨X⟩` by it, the complex $\mathrm{Ind}^\gamma_PP\langle X\rangle$ of free
`S`-modules on the variables.

This file develops the construction in coordinates: the coefficients $c_j(b)\in P$ of the variables
`x_j` in the expansion of `b` in the standard basis of normal Γ-monomials ([Avr98, Remark 6.2.1]),
the ideal `J`, the submodule above as the elements whose coefficients at the variables lie in `J`,
the differential of the complex of Γ-indecomposables as the matrix $c_j(\partial x_{j'})$ modulo
`J`, and the DG modules on which the elements of positive degree act by zero, which are the
complexes of `S`-modules.

## Main definitions

* `…GradedDividedPowerPolynomial.coefficientProj`: the projection `ε : P⟨X⟩ → P` onto the
  coefficients.
* `…GradedDividedPowerPolynomial.variableCoeffs`: the coefficients of the variables in an
  element of `P⟨X⟩`.
* `…GradedDividedPowerPolynomial.boundaryIdeal`: the ideal `J`.
* `…GradedDividedPowerPolynomial.decomposables`: the submodule $P+JX+PX^{(\geqslant 2)}$.
* `…GradedDividedPowerPolynomial.indecomposablesDifferentialCoeff`: the coordinates of the
  differential of the complex of Γ-indecomposables.

## Main results

* `…variableCoeffs_mul`: $c(xy)=\varepsilon(y)\,c(x)+\varepsilon(x)\,c(y)$.
* `…variableCoeffs_monomial_mul`: the coefficient of `x_j` in the element $x^{(\nu)}\cdot p$ of
  the standard basis is `p` if $x^{(\nu)}=x_j$ and `0` otherwise.
* `…map_mem_of_forall_generator_mem`: a linear map `P⟨X⟩ → P` which is a derivation modulo an
  ideal, with respect to `ε`, and sends the coefficients, the variables and the divided powers of
  the variables into the ideal takes its values in the ideal.
* `…zerothHomologyMk_coefficient_eq_zero_iff`: `J` is the kernel of `P → H₀(P⟨X⟩)`.
* `…variableCoeffs_d_sub_sum_mem`: modulo `J`, the coefficient of `x_j` in `∂b` is
  $\sum_{j'}c_{j'}(b)\,c_j(\partial x_{j'})$.
* `…d_mem_decomposables`: the submodule $P+JX+PX^{(\geqslant 2)}$ is stable under the
  differential.
* `…op_coefficient_smul_eq_zero_of_mem_boundaryIdeal`: a DG module on which the elements of
  positive degree act by zero is a complex of `S`-modules.

## Implementation notes

The print's `A` is `P` and the print's `A⟨X⟩` is `A`.  The coefficients of the variables are
defined without the standard basis, from the universal Γ-derivation
`…GradedDividedPowerPolynomial.universalGammaDerivation` of [Avr98, Proposition 6.2.3]: `c_j(b)`
is the component of degree zero of the coefficient of `dx_j` in the universal Γ-derivation of
`b`; `variableCoeffs_monomial_mul` identifies it with the coefficient in the standard basis
(AxiomMath's `…GradedDividedPowerPolynomial.monomial`).  The degree-zero component is Mathlib's
`GradedAlgebra.proj`, and the identification of the piece of degree zero with `P` is AxiomMath's
`DividedPowers.TateResolution.mem_grade_zero_iff_exists_coefficient`.

A complex of `S`-modules, as a DG module over `P⟨X⟩` through the augmentation `P⟨X⟩ → S`, is a
DG module `V` over `P⟨X⟩` on which the elements of positive degree act by zero (hypothesis `hV`).
Modules are right modules, graded cohomologically, with the conventions of the module docstring
of `GammaDerivation`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Construction 6.2.5, Remark 6.2.1.

## Tags

divided powers, Tate resolution, indecomposables, derivation
-/

universe u v w

open DifferentialGradedModule DirectSum

namespace DividedPowers.TateResolution.GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [CommRing P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A} (G : GradedDividedPowerPolynomial 𝒜 γ ι)

/-! ### The projection onto the coefficients -/

/-- The projection of `P⟨X⟩` onto its coefficient ring `P`: the component of degree zero of an
element, which is the image of a unique coefficient. -/
noncomputable def coefficientProj : A →ₗ[R] P :=
  (LinearEquiv.ofInjective ι.toLinearMap G.coefficient_injective).symm.toLinearMap ∘ₗ
    (GradedAlgebra.proj 𝒜 0).codRestrict (LinearMap.range ι.toLinearMap) fun a ↦
      (mem_grade_zero_iff_exists_coefficient G _).1 (SetLike.coe_mem (decompose 𝒜 a 0))

/-- The projection onto the coefficients of `a` is the coefficient whose image is the component
of degree zero of `a`. -/
theorem coefficient_coefficientProj (a : A) : ι (G.coefficientProj a) = (decompose 𝒜 a 0 : A) :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective ι.toLinearMap G.coefficient_injective).apply_symm_apply
      ((GradedAlgebra.proj 𝒜 0).codRestrict (LinearMap.range ι.toLinearMap) _ a))

/-- The projection onto the coefficients fixes the coefficients. -/
@[simp]
theorem coefficientProj_coefficient (p : P) : G.coefficientProj (ι p) = p :=
  G.coefficient_injective <| by
    rw [coefficient_coefficientProj, decompose_of_mem_same 𝒜 (G.coefficient_mem p)]

/-- The image of the projection of an element of degree zero is that element. -/
theorem coefficient_coefficientProj_of_mem {a : A} (ha : a ∈ 𝒜 0) :
    ι (G.coefficientProj a) = a := by
  rw [coefficient_coefficientProj, decompose_of_mem_same 𝒜 ha]

/-- The projection onto the coefficients kills the elements of positive degree. -/
theorem coefficientProj_of_mem {m : ℕ} (hm : m ≠ 0) {a : A} (ha : a ∈ 𝒜 m) :
    G.coefficientProj a = 0 :=
  G.coefficient_injective <| by
    rw [coefficient_coefficientProj, decompose_of_mem_ne 𝒜 ha hm, map_zero]

/-- The projection onto the coefficients kills the elements of nonzero cohomological degree. -/
theorem coefficientProj_of_mem_cohomologicalGrade {q : ℤ} (hq : q ≠ 0) {a : A}
    (ha : a ∈ cohomologicalGrade 𝒜 q) : G.coefficientProj a = 0 := by
  rcases eq_zero_or_exists_of_mem_cohomologicalGrade 𝒜 ha with rfl | ⟨m, rfl, hm⟩
  · exact map_zero _
  · exact G.coefficientProj_of_mem (by lia) hm

/-- The projection onto the coefficients is multiplicative. -/
theorem coefficientProj_mul (x y : A) :
    G.coefficientProj (x * y) = G.coefficientProj x * G.coefficientProj y :=
  G.coefficient_injective <| by
    rw [coefficient_coefficientProj, map_mul ι, coefficient_coefficientProj,
      coefficient_coefficientProj]
    exact map_mul (GradedRing.projZeroRingHom 𝒜) x y

/-- The projection onto the coefficients sends one to one. -/
@[simp]
theorem coefficientProj_one : G.coefficientProj 1 = 1 := by
  rw [← map_one ι, coefficientProj_coefficient]

/-- The projection onto the coefficients of a power is the power of the projection. -/
theorem coefficientProj_pow (x : A) (k : ℕ) :
    G.coefficientProj (x ^ k) = G.coefficientProj x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, coefficientProj_one]
  | succ k ih => rw [pow_succ, pow_succ, coefficientProj_mul, ih]

/-- The projection onto the coefficients kills the variables. -/
@[simp]
theorem coefficientProj_generator (j : G.Variable) : G.coefficientProj (G.generator j) = 0 :=
  G.coefficientProj_of_mem (G.varDegree_pos j).ne' (G.generator_mem_grade j)

/-- The projection onto the coefficients kills the powers `x^{(k)}`, `k ≥ 1`, of a variable. -/
theorem coefficientProj_variablePower (j : G.Variable) {k : ℕ} (hk : k ≠ 0) :
    G.coefficientProj (G.variablePower j k) = 0 := by
  rcases Nat.even_or_odd (G.varDegree j) with heven | hodd
  · rw [G.variablePower_of_even heven]
    exact G.coefficientProj_of_mem (Nat.mul_ne_zero hk (G.varDegree_pos j).ne')
      (G.dpow_generator_mem_grade heven k)
  · rw [G.variablePower_of_odd hodd, coefficientProj_pow, coefficientProj_generator,
      zero_pow hk]

/-- The projection onto the coefficients kills a nonempty product of elements it kills. -/
theorem coefficientProj_list_prod {l : List A} (hl : ∀ a ∈ l, G.coefficientProj a = 0)
    (hne : l ≠ []) : G.coefficientProj l.prod = 0 := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.prod_cons, coefficientProj_mul, hl a List.mem_cons_self, zero_mul]

/-! ### The coefficients of the variables -/

/-- The coefficients of the variables in the expansion of an element of `P⟨X⟩` in the standard
basis ([Avr98, Remark 6.2.1]: "The normal monomials form the standard basis of
$A\langle X\rangle^\natural$ over $A^\natural$"): `G.variableCoeffs b j` is the coefficient of
the normal monomial `x_j` in `b`.  It is the component of degree zero of the coefficient of
`dx_j` in the universal Γ-derivation of `b`. -/
noncomputable def variableCoeffs : A →ₗ[R] (G.Variable →₀ P) :=
  Finsupp.mapRange.linearMap G.coefficientProj ∘ₗ G.universalGammaDerivation

/-- The coefficient of `x_j` in `b` is the projection onto the coefficients of the coefficient
of `dx_j` in the universal Γ-derivation of `b`. -/
theorem variableCoeffs_apply (b : A) (j : G.Variable) :
    G.variableCoeffs b j = G.coefficientProj (G.universalGammaDerivation b j) :=
  rfl

/-- The coefficients of the variables in a coefficient vanish. -/
@[simp]
theorem variableCoeffs_coefficient (p : P) : G.variableCoeffs (ι p) = 0 := by
  rw [variableCoeffs, LinearMap.comp_apply,
    G.isGammaDerivation_universalGammaDerivation.map_coefficient, map_zero]

/-- The coefficients of the variables in `1` vanish. -/
@[simp]
theorem variableCoeffs_one : G.variableCoeffs 1 = 0 := by
  rw [← map_one ι, variableCoeffs_coefficient]

/-- The coefficient of `x_i` in the variable `x_j` is `1` for `i = j` and `0` otherwise. -/
@[simp]
theorem variableCoeffs_generator (j : G.Variable) :
    G.variableCoeffs (G.generator j) = Finsupp.single j 1 := by
  rw [variableCoeffs, LinearMap.comp_apply, universalGammaDerivation_generator,
    Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, coefficientProj_one]

/-- The coefficients of the variables in a product of homogeneous elements. -/
theorem variableCoeffs_mul_of_mem {i j : ℕ} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    G.variableCoeffs (x * y) =
      G.coefficientProj y • G.variableCoeffs x + G.coefficientProj x • G.variableCoeffs y := by
  ext k
  rw [variableCoeffs_apply, G.isGammaDerivation_universalGammaDerivation.map_mul hx hy,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    op_smul_eq_mul, op_smul_eq_mul, map_add, map_smul, coefficientProj_mul, coefficientProj_mul,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, variableCoeffs_apply,
    variableCoeffs_apply, smul_eq_mul, smul_eq_mul]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [zero_mul, pow_zero, one_smul, mul_comm, mul_comm (G.coefficientProj x)]
  · rw [G.coefficientProj_of_mem hi.ne' hx, mul_zero, smul_zero, zero_mul, mul_comm]

/-- **The coefficients of the variables in a product**: with `ε` the projection onto the
coefficients, $c(xy)=\varepsilon(y)\,c(x)+\varepsilon(x)\,c(y)$. -/
theorem variableCoeffs_mul (x y : A) :
    G.variableCoeffs (x * y) =
      G.coefficientProj y • G.variableCoeffs x + G.coefficientProj x • G.variableCoeffs y := by
  induction y using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous y =>
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous x => exact G.variableCoeffs_mul_of_mem x.2 y.2
    | add x x' hx hx' =>
      rw [add_mul, map_add, hx, hx', map_add, map_add, smul_add, add_smul]
      abel
  | add y y' hy hy' =>
    rw [mul_add, map_add, hy, hy', map_add, map_add, smul_add, add_smul]
    abel

/-- The coefficients of the variables are linear over the coefficient ring. -/
theorem variableCoeffs_coefficient_mul (p : P) (b : A) :
    G.variableCoeffs (ι p * b) = p • G.variableCoeffs b := by
  rw [variableCoeffs_mul, variableCoeffs_coefficient, smul_zero, zero_add,
    coefficientProj_coefficient]

/-- The coefficients of the variables are linear over the coefficient ring, on the right. -/
theorem variableCoeffs_mul_coefficient (b : A) (p : P) :
    G.variableCoeffs (b * ι p) = p • G.variableCoeffs b := by
  rw [← G.coefficient_mul_comm, variableCoeffs_coefficient_mul]

/-- The coefficients of the variables vanish on a product of two elements whose components of
degree zero vanish. -/
theorem variableCoeffs_mul_of_coefficientProj_eq_zero {x y : A} (hx : G.coefficientProj x = 0)
    (hy : G.coefficientProj y = 0) : G.variableCoeffs (x * y) = 0 := by
  rw [variableCoeffs_mul, hx, hy, zero_smul, zero_smul, add_zero]

/-- A product of two elements of positive degree is decomposable: its coefficients at the
variables vanish. -/
theorem variableCoeffs_mul_of_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {x y : A} (hx : x ∈ 𝒜 m)
    (hy : y ∈ 𝒜 n) : G.variableCoeffs (x * y) = 0 :=
  G.variableCoeffs_mul_of_coefficientProj_eq_zero (G.coefficientProj_of_mem hm.ne' hx)
    (G.coefficientProj_of_mem hn.ne' hy)

/-- The divided powers $x^{(k)}$, $k\ge 2$, of a variable of even degree are decomposable. -/
theorem variableCoeffs_dpow_generator (j : G.Variable) (hj : Even (G.varDegree j)) {k : ℕ}
    (hk : 2 ≤ k) : G.variableCoeffs (γ.dpow k (G.generator j)) = 0 := by
  rw [variableCoeffs, LinearMap.comp_apply,
    G.isGammaDerivation_universalGammaDerivation.map_dpow_generator j hj (by lia),
    universalGammaDerivation_generator_smul, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_single, G.coefficientProj_of_mem
      (Nat.mul_ne_zero (by lia) (G.varDegree_pos j).ne') (G.dpow_generator_mem_grade hj (k - 1)),
    Finsupp.single_zero]

/-- Only the variables of degree `n` occur in an element of degree `n`. -/
theorem varDegree_eq_of_variableCoeffs_ne_zero {n : ℕ} {b : A} (hb : b ∈ 𝒜 n) {j : G.Variable}
    (h : G.variableCoeffs b j ≠ 0) : G.varDegree j = n := by
  by_contra hne
  have hmem := G.universalGammaDerivation_mem
    (show b ∈ cohomologicalGrade 𝒜 (-(n : ℤ)) by rwa [cohomologicalGrade_neg_natCast]) j
  exact h (G.coefficientProj_of_mem_cohomologicalGrade (by lia) hmem)

/-! ### The coefficients of the variables in the standard basis -/

/-- The coefficients of the variables in the power $x_j^{(k)}$: it is the variable $x_j$ for
`k = 1` and decomposable or constant otherwise. -/
theorem variableCoeffs_variablePower (j : G.Variable) (k : ℕ) :
    G.variableCoeffs (G.variablePower j k) = if k = 1 then Finsupp.single j 1 else 0 := by
  rcases k with _ | _ | k
  · simp
  · simp
  · rw [ite_eq_right (by lia)]
    rcases Nat.even_or_odd (G.varDegree j) with heven | hodd
    · rw [G.variablePower_of_even heven]
      exact G.variableCoeffs_dpow_generator j heven (by lia)
    · rw [G.variablePower_of_odd hodd, pow_succ]
      exact G.variableCoeffs_mul_of_coefficientProj_eq_zero
        (by rw [coefficientProj_pow, coefficientProj_generator, zero_pow (by lia)])
        (G.coefficientProj_generator j)

/-- The coefficients of the variables vanish on a product of at least two elements whose
components of degree zero vanish. -/
theorem variableCoeffs_list_prod {l : List A} (hl : ∀ a ∈ l, G.coefficientProj a = 0)
    (h2 : 2 ≤ l.length) : G.variableCoeffs l.prod = 0 := by
  match l, h2 with
  | a :: b :: t, _ =>
    rw [List.prod_cons]
    exact G.variableCoeffs_mul_of_coefficientProj_eq_zero (hl a List.mem_cons_self)
      (G.coefficientProj_list_prod (fun x hx ↦ hl x (List.mem_cons_of_mem a hx))
        (List.cons_ne_nil b t))

/-- An exponent vector with at most one variable is that of a power of one variable. -/
theorem exists_eq_single_of_card_support_le_one {ν : G.Variable →₀ ℕ} (hν : ν.support.card ≤ 1)
    (j : G.Variable) : ∃ i k, ν = Finsupp.single i k := by
  rcases Nat.eq_zero_or_pos ν.support.card with h0 | hpos
  · exact ⟨j, 0, by rw [Finsupp.single_zero, ← Finsupp.support_eq_empty, ← Finset.card_eq_zero,
      h0]⟩
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (le_antisymm hν hpos)
    exact ⟨i, ν i, (Finsupp.support_eq_singleton.1 hi).2⟩

section LinearOrder

variable [LinearOrder G.Variable]

/-- The normal monomial with the single variable `x_i` and exponent `k` is $x_i^{(k)}$. -/
theorem monomial_single (i : G.Variable) (k : ℕ) :
    G.monomial (Finsupp.single i k) = G.variablePower i k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [Finsupp.single_zero, monomial_zero, variablePower_zero]
  · rw [monomial, Finsupp.support_single i hk, Finset.sort_singleton, List.map_singleton,
      List.prod_singleton, Finsupp.single_eq_same]

/-- The coefficients of the variables in a normal monomial with at least two variables vanish. -/
theorem variableCoeffs_monomial_of_two_le_card {ν : G.Variable →₀ ℕ} (hν : 2 ≤ ν.support.card) :
    G.variableCoeffs (G.monomial ν) = 0 :=
  G.variableCoeffs_list_prod (fun a ha ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    exact G.coefficientProj_variablePower i
      (Finsupp.mem_support_iff.1 ((Finset.mem_sort _).1 hi))) (by
    rwa [List.length_map, Finset.length_sort])

/-- The coefficient of `x_j` in the normal monomial $x^{(\nu)}$ is `1` if the monomial is `x_j`
and `0` otherwise. -/
theorem variableCoeffs_monomial (ν : G.Variable →₀ ℕ) (j : G.Variable) :
    G.variableCoeffs (G.monomial ν) j = if ν = Finsupp.single j 1 then 1 else 0 := by
  rcases Nat.lt_or_ge ν.support.card 2 with hlt | hge
  · obtain ⟨i, k, rfl⟩ := G.exists_eq_single_of_card_support_le_one (Nat.lt_succ_iff.1 hlt) j
    rw [monomial_single, variableCoeffs_variablePower]
    by_cases hk : k = 1
    · subst hk
      simp [Finsupp.single_apply, Finsupp.single_eq_single_iff]
    · simp [hk, Finsupp.single_eq_single_iff]
  · rw [G.variableCoeffs_monomial_of_two_le_card hge, Finsupp.zero_apply, ite_eq_right]
    rintro rfl
    rw [Finsupp.support_single j one_ne_zero, Finset.card_singleton] at hge
    lia

/-- **The coefficients of the variables on the standard basis** ([Avr98, Remark 6.2.1]): the
coefficient of `x_j` in $x^{(\nu)}\cdot p$ is `p` if the normal monomial $x^{(\nu)}$ is `x_j` and
`0` otherwise, for every order of the variables. -/
theorem variableCoeffs_monomial_mul (ν : G.Variable →₀ ℕ) (p : P) (j : G.Variable) :
    G.variableCoeffs (G.monomial ν * ι p) j = if ν = Finsupp.single j 1 then p else 0 := by
  rw [variableCoeffs_mul_coefficient, Finsupp.smul_apply, variableCoeffs_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero]

/-! ### Maps that are derivations modulo an ideal -/

end LinearOrder

section Derivation

variable (I : Ideal P) (F : A →ₗ[R] P)

/-- A congruence $F(xy)\equiv\varepsilon(y)F(x)+\varepsilon(x)F(y)$ modulo an ideal, for `ε` the
projection onto the coefficients, holds for all `x`, `y` if it holds for homogeneous ones. -/
theorem map_mul_sub_mem_of_forall_mem
    (hmul : ∀ (m n : ℕ) (x y : A), x ∈ 𝒜 m → y ∈ 𝒜 n →
      F (x * y) - (G.coefficientProj y * F x + G.coefficientProj x * F y) ∈ I) (x y : A) :
    F (x * y) - (G.coefficientProj y * F x + G.coefficientProj x * F y) ∈ I := by
  induction y using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous y =>
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous x => exact hmul _ _ _ _ x.2 y.2
    | add x x' hx hx' =>
      have h := I.add_mem hx hx'
      rwa [show F ((x + x') * y) - (G.coefficientProj y * F (x + x') +
        G.coefficientProj (x + x') * F y) = F (x * y) - (G.coefficientProj y * F x +
          G.coefficientProj x * F y) + (F (x' * y) - (G.coefficientProj y * F x' +
            G.coefficientProj x' * F y)) by simp only [add_mul, map_add, mul_add]; ring]
  | add y y' hy hy' =>
    have h := I.add_mem hy hy'
    rwa [show F (x * (y + y')) - (G.coefficientProj (y + y') * F x +
      G.coefficientProj x * F (y + y')) = F (x * y) - (G.coefficientProj y * F x +
        G.coefficientProj x * F y) + (F (x * y') - (G.coefficientProj y' * F x +
          G.coefficientProj x * F y')) by simp only [add_mul, map_add, mul_add]; ring]

variable {I F}
  (hmul : ∀ (m n : ℕ) (x y : A), x ∈ 𝒜 m → y ∈ 𝒜 n →
    F (x * y) - (G.coefficientProj y * F x + G.coefficientProj x * F y) ∈ I)

include hmul

/-- A derivation modulo an ideal sends into the ideal the products of two elements whose
components of degree zero vanish. -/
theorem map_mul_mem_of_coefficientProj_eq_zero {x y : A} (hx : G.coefficientProj x = 0)
    (hy : G.coefficientProj y = 0) : F (x * y) ∈ I := by
  have h := G.map_mul_sub_mem_of_forall_mem I F hmul x y
  rwa [hx, hy, zero_mul, zero_mul, add_zero, sub_zero] at h

/-- A derivation modulo an ideal which sends `1` into the ideal sends into the ideal the products
of elements whose components of degree zero vanish and which it sends into the ideal. -/
theorem map_list_prod_mem (h1 : F 1 ∈ I) {l : List A}
    (hl : ∀ a ∈ l, G.coefficientProj a = 0 ∧ F a ∈ I) : F l.prod ∈ I := by
  match l with
  | [] => exact h1
  | [a] =>
    rw [List.prod_singleton]
    exact (hl a List.mem_cons_self).2
  | a :: b :: t =>
    rw [List.prod_cons]
    exact G.map_mul_mem_of_coefficientProj_eq_zero hmul (hl a List.mem_cons_self).1
      (G.coefficientProj_list_prod (fun x hx ↦ (hl x (List.mem_cons_of_mem a hx)).1)
        (List.cons_ne_nil b t))

variable (hcoeff : ∀ p, F (ι p) ∈ I) (hgen : ∀ j, F (G.generator j) ∈ I)
  (hdpow : ∀ j, Even (G.varDegree j) → ∀ k, 2 ≤ k → F (γ.dpow k (G.generator j)) ∈ I)

include hcoeff hgen hdpow

/-- A derivation modulo an ideal which sends the coefficients, the variables and the divided
powers of the variables of even degree into the ideal sends the powers $x_j^{(k)}$ into it. -/
theorem map_variablePower_mem (j : G.Variable) (k : ℕ) : F (G.variablePower j k) ∈ I := by
  rcases k with _ | _ | k
  · rw [variablePower_zero, ← map_one ι]
    exact hcoeff 1
  · rw [variablePower_one]
    exact hgen j
  · rcases Nat.even_or_odd (G.varDegree j) with heven | hodd
    · rw [G.variablePower_of_even heven]
      exact hdpow j heven _ (by lia)
    · rw [G.variablePower_of_odd hodd, pow_succ]
      exact G.map_mul_mem_of_coefficientProj_eq_zero hmul
        (by rw [coefficientProj_pow, coefficientProj_generator, zero_pow (by lia)])
        (G.coefficientProj_generator j)

/-- A derivation modulo an ideal which sends the coefficients, the variables and the divided
powers of the variables of even degree into the ideal sends the elements $x^{(\nu)}\cdot p$ of
the standard basis into it. -/
theorem map_monomial_mul_mem [LinearOrder G.Variable] (ν : G.Variable →₀ ℕ) (p : P) :
    F (G.monomial ν * ι p) ∈ I := by
  have h1 : F 1 ∈ I := by
    rw [← map_one ι]
    exact hcoeff 1
  have hν : F (G.monomial ν) ∈ I := G.map_list_prod_mem hmul h1 fun a ha ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    exact ⟨G.coefficientProj_variablePower i
      (Finsupp.mem_support_iff.1 ((Finset.mem_sort _).1 hi)),
      G.map_variablePower_mem hmul hcoeff hgen hdpow i _⟩
  have h := G.map_mul_sub_mem_of_forall_mem I F hmul (G.monomial ν) (ι p)
  rw [coefficientProj_coefficient] at h
  have h' := I.add_mem h (I.add_mem (I.mul_mem_left p hν)
    (I.mul_mem_left (G.coefficientProj (G.monomial ν)) (hcoeff p)))
  rwa [sub_add_cancel] at h'

/-- **Derivations modulo an ideal are determined by the variables.**  Let `F : P⟨X⟩ → P` be
linear with $F(xy)\equiv\varepsilon(y)F(x)+\varepsilon(x)F(y)$ modulo an ideal `I`, where `ε` is
the projection onto the coefficients.  If `F` sends the coefficients, the variables and the
divided powers $x^{(k)}$, $k\ge 2$, of the variables of even degree into `I`, then `F` takes its
values in `I`. -/
theorem map_mem_of_forall_generator_mem (b : A) : F b ∈ I := by
  let _ : LinearOrder G.Variable := IsWellOrder.linearOrder WellOrderingRel
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero =>
    rw [map_zero]
    exact I.zero_mem
  | @homogeneous n b =>
    obtain ⟨c, -, hc⟩ := G.exists_monomialSumMap_eq n b.2
    rw [← hc, monomialSumMap_apply, map_finsuppSum]
    exact I.sum_mem fun ν _ ↦ G.map_monomial_mul_mem hmul hcoeff hgen hdpow ν _
  | add b b' hb hb' =>
    rw [map_add]
    exact I.add_mem hb hb'

end Derivation

/-! ### The ideal `J` and the Γ-decomposables -/

section Differential

variable (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d]

/-- **Construction 6.2.5** [Avr98], the ideal `J`. The ideal of the coefficients `p : P` whose image
in `P⟨X⟩` is a boundary.

Source statement: "Let $J$ denote the kernel of the morphism $A\to S=H_0(A\langle X\rangle)$, and
let $X^{(\geqslant 2)}$ be the set of normal Γ-monomials $x_\mu^{(i_\mu)}\cdots x_\nu^{(i_\nu)}$
that are decomposable, that is, satisfy $i_\mu+\cdots+i_\nu\geq 2$. It is clear that
$A+JX+AX^{(\geqslant 2)}$ is a DG submodule of $A\langle X\rangle$ over $A$, hence the projection
$\pi\colon A\langle X\rangle\to A\langle X\rangle/(A+JX+AX^{(\geqslant 2)})$ defines a complex of
free $S$–modules $\mathrm{Ind}^\gamma_AA\langle X\rangle\colon\ \cdots\to
SX_{n+1}\xrightarrow{\delta_{n+1}}SX_n\to\cdots$."

This is the first clause. The print's `A` is `P` and its $A\langle X\rangle$ is `A`. The kernel of
`P → H₀(P⟨X⟩)` consists of the coefficients which are boundaries of elements of degree one, and `S`
is the quotient `P ⧸ G.boundaryIdeal d`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.5" "(the ideal J), coefficients in degree 0, variables in positive degree"]
def boundaryIdeal : Ideal P where
  carrier := {p | ∃ b ∈ 𝒜 1, d b = ι p}
  add_mem' := by
    rintro p q ⟨b, hb, hbp⟩ ⟨c, hc, hcq⟩
    exact ⟨b + c, add_mem hb hc, by rw [map_add, map_add, hbp, hcq]⟩
  zero_mem' := ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  smul_mem' q p := by
    rintro ⟨b, hb, hbp⟩
    refine ⟨ι q * b, zero_add 1 ▸ SetLike.mul_mem_graded (G.coefficient_mem q) hb, ?_⟩
    rw [IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) (d := d) (G.coefficient_mem q) hb,
      IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := d) (G.coefficient_mem q), zero_mul,
      zero_add, pow_zero, one_smul, hbp, smul_eq_mul, map_mul]

variable {G d} in
/-- A coefficient lies in `J` exactly when its image in `P⟨X⟩` is the boundary of an element of
degree one. -/
theorem mem_boundaryIdeal {p : P} : p ∈ G.boundaryIdeal d ↔ ∃ b ∈ 𝒜 1, d b = ι p :=
  Iff.rfl

/-- The ideal `J` is the kernel of the map from the coefficients to the zeroth homology of
`P⟨X⟩`: the class of a coefficient vanishes exactly when the coefficient lies in `J`. -/
theorem zerothHomologyMk_coefficient_eq_zero_iff {p : P} :
    zerothHomologyMk 𝒜 d (ι p) = 0 ↔ p ∈ G.boundaryIdeal d :=
  zerothHomologyMk_eq_zero_iff_of_mem (G.coefficient_mem p)

/-- The component of degree zero of a boundary lies in `J`. -/
theorem coefficientProj_d_mem_boundaryIdeal (x : A) :
    G.coefficientProj (d x) ∈ G.boundaryIdeal d := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous m x =>
    rcases m with _ | _ | m
    · rw [IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := d) x.2, map_zero]
      exact Ideal.zero_mem _
    · exact ⟨x, x.2, (G.coefficient_coefficientProj_of_mem
        (IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (d := d) x.2)).symm⟩
    · rw [G.coefficientProj_of_mem (Nat.succ_ne_zero m)
        (IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (d := d) x.2)]
      exact Ideal.zero_mem _
  | add x x' hx hx' =>
    rw [map_add, map_add]
    exact Ideal.add_mem _ hx hx'

/-- **Construction 6.2.5** [Avr98], the submodule $A+JX+AX^{(\geqslant 2)}$. The elements of `P⟨X⟩`
whose coefficients at the variables lie in `J`.

Source statement: "Let $J$ denote the kernel of the morphism $A\to S=H_0(A\langle X\rangle)$, and
let $X^{(\geqslant 2)}$ be the set of normal Γ-monomials $x_\mu^{(i_\mu)}\cdots x_\nu^{(i_\nu)}$
that are decomposable, that is, satisfy $i_\mu+\cdots+i_\nu\geq 2$. It is clear that
$A+JX+AX^{(\geqslant 2)}$ is a DG submodule of $A\langle X\rangle$ over $A$, hence the projection
$\pi\colon A\langle X\rangle\to A\langle X\rangle/(A+JX+AX^{(\geqslant 2)})$ defines a complex of
free $S$–modules $\mathrm{Ind}^\gamma_AA\langle X\rangle\colon\ \cdots\to
SX_{n+1}\xrightarrow{\delta_{n+1}}SX_n\to\cdots$."

This is the submodule $A+JX+AX^{(\geqslant 2)}$, in coordinates: an element lies in it exactly when
its coefficients `variableCoeffs` at the normal monomials $x_j$ lie in `J`, the coefficients at the
other normal monomials being arbitrary. The print's `A` is `P` and its $A\langle X\rangle$ is
`A`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.5" "(the submodule), coefficients in degree 0, variables in positive degree"]
def decomposables : Submodule R A where
  carrier := {b | ∀ j, G.variableCoeffs b j ∈ G.boundaryIdeal d}
  add_mem' hb hb' j := by
    rw [map_add, Finsupp.add_apply]
    exact Ideal.add_mem _ (hb j) (hb' j)
  zero_mem' j := by
    rw [map_zero, Finsupp.zero_apply]
    exact Ideal.zero_mem _
  smul_mem' r b hb j := by
    rw [map_smul, Finsupp.smul_apply, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (hb j)

variable {G d} in
/-- An element is Γ-decomposable exactly when its coefficients at the variables lie in `J`. -/
theorem mem_decomposables {b : A} :
    b ∈ G.decomposables d ↔ ∀ j, G.variableCoeffs b j ∈ G.boundaryIdeal d :=
  Iff.rfl

/-- **Construction 6.2.5** [Avr98], the submodule $A+JX+AX^{(\geqslant 2)}$ is stable under
multiplication by the coefficients.

Source statement: "Let $J$ denote the kernel of the morphism $A\to S=H_0(A\langle X\rangle)$, and
let $X^{(\geqslant 2)}$ be the set of normal Γ-monomials $x_\mu^{(i_\mu)}\cdots x_\nu^{(i_\nu)}$
that are decomposable, that is, satisfy $i_\mu+\cdots+i_\nu\geq 2$. It is clear that
$A+JX+AX^{(\geqslant 2)}$ is a DG submodule of $A\langle X\rangle$ over $A$, hence the projection
$\pi\colon A\langle X\rangle\to A\langle X\rangle/(A+JX+AX^{(\geqslant 2)})$ defines a complex of
free $S$–modules $\mathrm{Ind}^\gamma_AA\langle X\rangle\colon\ \cdots\to
SX_{n+1}\xrightarrow{\delta_{n+1}}SX_n\to\cdots$."

This is the clause "over $A$" of "a DG submodule of $A\langle X\rangle$ over $A$". The print's `A`
is `P` and its $A\langle X\rangle$ is `A`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.5"
  "(submodule over the coefficients), coefficients in degree 0, variables in positive degree"]
theorem coefficient_mul_mem_decomposables (p : P) {b : A} (hb : b ∈ G.decomposables d) :
    ι p * b ∈ G.decomposables d := fun j ↦ by
  rw [variableCoeffs_coefficient_mul, Finsupp.smul_apply, smul_eq_mul]
  exact Ideal.mul_mem_left _ _ (hb j)

/-- The coordinate at `x_j` of the differential of the complex of Γ-indecomposables
([Avr98, Construction 6.2.5]: "a complex of free $S$–modules $\mathrm{Ind}^\gamma_A
A\langle X\rangle\colon\ \cdots\to SX_{n+1}\xrightarrow{\delta_{n+1}}SX_n\to\cdots$"), before
reduction modulo `J`: it sends a family $(p_{j'})$ of coefficients to
$\sum_{j'}p_{j'}\,c_j(\partial x_{j'})$, for $c_j$ the coefficient of `x_j`. -/
noncomputable def indecomposablesDifferentialCoeff (j : G.Variable) :
    (G.Variable →₀ P) →ₗ[R] P :=
  Finsupp.lsum R fun j' ↦ LinearMap.mulRight R (G.variableCoeffs (d (G.generator j')) j)

omit [IsDifferentialGradedAlgebra 𝒜 d] in
/-- The coordinate at `x_j` of the differential of the Γ-indecomposables sends $(p_{j'})$ to
$\sum_{j'}p_{j'}\,c_j(\partial x_{j'})$. -/
theorem indecomposablesDifferentialCoeff_apply (j : G.Variable) (c : G.Variable →₀ P) :
    G.indecomposablesDifferentialCoeff d j c =
      c.sum fun j' p ↦ p * G.variableCoeffs (d (G.generator j')) j :=
  rfl

omit [IsDifferentialGradedAlgebra 𝒜 d] in
/-- The coordinates of the differential of the Γ-indecomposables are linear over the coefficient
ring. -/
theorem indecomposablesDifferentialCoeff_smul (j : G.Variable) (p : P) (c : G.Variable →₀ P) :
    G.indecomposablesDifferentialCoeff d j (p • c) =
      p * G.indecomposablesDifferentialCoeff d j c := by
  rw [indecomposablesDifferentialCoeff_apply, indecomposablesDifferentialCoeff_apply,
    Finsupp.sum_smul_index (fun _ ↦ zero_mul _), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ ↦ mul_assoc _ _ _

/-- The coordinates of the differential of the Γ-indecomposables send the families with values in
`J` into `J`. -/
theorem indecomposablesDifferentialCoeff_mem (j : G.Variable) {c : G.Variable →₀ P}
    (hc : ∀ j', c j' ∈ G.boundaryIdeal d) :
    G.indecomposablesDifferentialCoeff d j c ∈ G.boundaryIdeal d :=
  Ideal.sum_mem _ fun j' _ ↦ Ideal.mul_mem_right _ _ (hc j')

/-- The coefficient of `x_j` in the differential of a product of homogeneous elements: modulo
`J`, $c_j(\partial(xy))\equiv\varepsilon(y)\,c_j(\partial x)+\varepsilon(x)\,c_j(\partial y)$. -/
theorem variableCoeffs_d_mul_sub_mem {m n : ℕ} {x y : A} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 n)
    (j : G.Variable) :
    G.variableCoeffs (d (x * y)) j - (G.coefficientProj y * G.variableCoeffs (d x) j +
      G.coefficientProj x * G.variableCoeffs (d y) j) ∈ G.boundaryIdeal d := by
  have hdx := G.coefficientProj_d_mem_boundaryIdeal d x
  have hdy := G.coefficientProj_d_mem_boundaryIdeal d y
  rw [IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) (d := d) hx hy, map_add, map_smul,
    variableCoeffs_mul, variableCoeffs_mul]
  rcases m with _ | m
  · rw [pow_zero, one_smul, show (G.coefficientProj y • G.variableCoeffs (d x) +
      G.coefficientProj (d x) • G.variableCoeffs y + (G.coefficientProj (d y) •
        G.variableCoeffs x + G.coefficientProj x • G.variableCoeffs (d y))) j -
      (G.coefficientProj y * G.variableCoeffs (d x) j +
        G.coefficientProj x * G.variableCoeffs (d y) j) =
      G.coefficientProj (d x) * G.variableCoeffs y j +
        G.coefficientProj (d y) * G.variableCoeffs x j by
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hdx) (Ideal.mul_mem_right _ _ hdy)
  · rw [G.coefficientProj_of_mem (Nat.succ_ne_zero m) hx, zero_smul, add_zero, zero_mul,
      add_zero, show (G.coefficientProj y • G.variableCoeffs (d x) +
        G.coefficientProj (d x) • G.variableCoeffs y + (-1 : R) ^ (m + 1) •
          G.coefficientProj (d y) • G.variableCoeffs x) j -
        G.coefficientProj y * G.variableCoeffs (d x) j =
      G.coefficientProj (d x) * G.variableCoeffs y j +
        (-1 : R) ^ (m + 1) • (G.coefficientProj (d y) * G.variableCoeffs x j) by
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hdx)
      (Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_right _ _ hdy))

variable [IsCompatibleWithDifferential γ d]

/-- The differential of a divided power $x^{(k)}$, $k\ge 2$, of a variable of even degree is
decomposable. -/
theorem variableCoeffs_d_dpow_generator (j : G.Variable) (hj : Even (G.varDegree j)) {k : ℕ}
    (hk : 2 ≤ k) : G.variableCoeffs (d (γ.dpow k (G.generator j))) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, G.varDegree j = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (G.varDegree_pos j).ne'
  have hd : d (G.generator j) ∈ 𝒜 m :=
    IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (d := d) (hm ▸ G.generator_mem_grade j)
  rw [IsCompatibleWithDifferential.d_dpow (γ := γ) (d := d) (by lia)
    (G.generator_mem_positiveEvenPart hj)]
  exact G.variableCoeffs_mul_of_coefficientProj_eq_zero
    (G.coefficientProj_of_mem (by rintro rfl; rw [hm] at hj; exact absurd hj (by decide)) hd)
    (G.coefficientProj_of_mem (Nat.mul_ne_zero (by lia) (G.varDegree_pos j).ne')
      (G.dpow_generator_mem_grade hj (k - 1)))

/-- **Construction 6.2.5** [Avr98], the differential of the complex of Γ-indecomposables in
coordinates. Modulo `J`, the coefficient of `x_j` in `∂b` is $\sum_{j'}c_{j'}(b)\,c_j(\partial
x_{j'})$, for $c_{j'}$ the coefficient of $x_{j'}$.

Source statement: "Let $J$ denote the kernel of the morphism $A\to S=H_0(A\langle X\rangle)$, and
let $X^{(\geqslant 2)}$ be the set of normal Γ-monomials $x_\mu^{(i_\mu)}\cdots x_\nu^{(i_\nu)}$
that are decomposable, that is, satisfy $i_\mu+\cdots+i_\nu\geq 2$. It is clear that
$A+JX+AX^{(\geqslant 2)}$ is a DG submodule of $A\langle X\rangle$ over $A$, hence the projection
$\pi\colon A\langle X\rangle\to A\langle X\rangle/(A+JX+AX^{(\geqslant 2)})$ defines a complex of
free $S$–modules $\mathrm{Ind}^\gamma_AA\langle X\rangle\colon\ \cdots\to
SX_{n+1}\xrightarrow{\delta_{n+1}}SX_n\to\cdots$."

The complex is rendered in coordinates: the class of `b` in $A\langle X\rangle/(A+JX+AX^{(\geqslant
2)})$ is the family of the classes modulo `J` of the coefficients $c_j(b)$, and the statement says
that the differential induced by `∂` is the `S`-linear map $\delta$ with the matrix $c_j(\partial
x_{j'})$ modulo `J` (`indecomposablesDifferentialCoeff`). The print's `A` is `P` and its $A\langle
X\rangle$ is `A`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.5"
  "(the differential of the complex), coefficients in degree 0, variables in positive degree"]
theorem variableCoeffs_d_sub_sum_mem (b : A) (j : G.Variable) :
    G.variableCoeffs (d b) j -
        (G.variableCoeffs b).sum (fun j' p ↦ p * G.variableCoeffs (d (G.generator j')) j) ∈
      G.boundaryIdeal d := by
  refine G.map_mem_of_forall_generator_mem (I := G.boundaryIdeal d)
    (F := Finsupp.lapply j ∘ₗ G.variableCoeffs ∘ₗ d -
      G.indecomposablesDifferentialCoeff d j ∘ₗ G.variableCoeffs)
    (fun m n x y hx hy ↦ ?_) (fun p ↦ ?_) (fun i ↦ ?_) (fun i hi k hk ↦ ?_) b
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lapply_apply,
      variableCoeffs_mul, map_add, indecomposablesDifferentialCoeff_smul]
    have h := G.variableCoeffs_d_mul_sub_mem d hx hy j
    rwa [show G.variableCoeffs (d (x * y)) j - (G.coefficientProj y *
        G.indecomposablesDifferentialCoeff d j (G.variableCoeffs x) + G.coefficientProj x *
          G.indecomposablesDifferentialCoeff d j (G.variableCoeffs y)) -
      (G.coefficientProj y * (G.variableCoeffs (d x) j -
          G.indecomposablesDifferentialCoeff d j (G.variableCoeffs x)) +
        G.coefficientProj x * (G.variableCoeffs (d y) j -
          G.indecomposablesDifferentialCoeff d j (G.variableCoeffs y))) =
      G.variableCoeffs (d (x * y)) j - (G.coefficientProj y * G.variableCoeffs (d x) j +
        G.coefficientProj x * G.variableCoeffs (d y) j) by ring]
  · simp [IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := d) (G.coefficient_mem p)]
  · simp [indecomposablesDifferentialCoeff_apply]
  · simp [G.variableCoeffs_d_dpow_generator d i hi hk, G.variableCoeffs_dpow_generator i hi hk]

/-- **Construction 6.2.5** [Avr98], the submodule $A+JX+AX^{(\geqslant 2)}$ is stable under the
differential.

Source statement: "Let $J$ denote the kernel of the morphism $A\to S=H_0(A\langle X\rangle)$, and
let $X^{(\geqslant 2)}$ be the set of normal Γ-monomials $x_\mu^{(i_\mu)}\cdots x_\nu^{(i_\nu)}$
that are decomposable, that is, satisfy $i_\mu+\cdots+i_\nu\geq 2$. It is clear that
$A+JX+AX^{(\geqslant 2)}$ is a DG submodule of $A\langle X\rangle$ over $A$, hence the projection
$\pi\colon A\langle X\rangle\to A\langle X\rangle/(A+JX+AX^{(\geqslant 2)})$ defines a complex of
free $S$–modules $\mathrm{Ind}^\gamma_AA\langle X\rangle\colon\ \cdots\to
SX_{n+1}\xrightarrow{\delta_{n+1}}SX_n\to\cdots$."

This is the clause "DG submodule". The print's `A` is `P` and its $A\langle X\rangle$ is `A`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.5" "(DG submodule), coefficients in degree 0, variables in positive degree"]
theorem d_mem_decomposables {b : A} (hb : b ∈ G.decomposables d) : d b ∈ G.decomposables d :=
  fun j ↦ by
    have h := Ideal.add_mem _ (G.variableCoeffs_d_sub_sum_mem d b j)
      (G.indecomposablesDifferentialCoeff_mem d j hb)
    rwa [indecomposablesDifferentialCoeff_apply, sub_add_cancel] at h

end Differential

/-! ### Complexes of `S`-modules -/

section Module

variable (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d]
  {V : DifferentialGradedModule.{u, w, w} (regradedDifferentialGradedAlgebra 𝒜 d)}
  (hV : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → ∀ v : V.M, MulOpposite.op a • v = 0)

include hV

/-- On a DG module over `P⟨X⟩` on which the elements of positive degree act by zero, an element
acts as its component of degree zero. -/
theorem op_smul_eq_op_coefficient_coefficientProj_smul (a : A) (v : V.M) :
    MulOpposite.op a • v = MulOpposite.op (ι (G.coefficientProj a)) • v := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous m a =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [G.coefficient_coefficientProj_of_mem a.2]
    · rw [hV m a hm a.2 v, G.coefficientProj_of_mem hm.ne' a.2, map_zero, MulOpposite.op_zero,
        zero_smul]
  | add a a' ha ha' =>
    rw [MulOpposite.op_add, add_smul, ha, ha', map_add, map_add, MulOpposite.op_add, add_smul]

/-- On a DG module over `P⟨X⟩` on which the elements of positive degree act by zero, the
coefficients in `J` act by zero: such a module is a complex of modules over `S = P/J`. -/
theorem op_coefficient_smul_eq_zero_of_mem_boundaryIdeal {p : P} (hp : p ∈ G.boundaryIdeal d)
    (v : V.M) : MulOpposite.op (ι p) • v = 0 := by
  obtain ⟨b, hb, hbp⟩ := hp
  induction v using DirectSum.Decomposition.inductionOn V.grading with
  | zero => exact smul_zero _
  | @homogeneous n v =>
    have h : V.d (MulOpposite.op b • (v : V.M)) = MulOpposite.op b • V.d v +
        (n.negOnePow : ℤ) • (MulOpposite.op (d b) • (v : V.M)) := leibniz_apply V n v v.2 b
    rw [hV 1 b one_pos hb, hV 1 b one_pos hb, map_zero, zero_add, ← Units.smul_def] at h
    rw [← hbp]
    exact (smul_eq_zero_iff_eq _).1 h.symm
  | add v v' hv hv' => rw [smul_add, hv, hv', add_zero]

end Module

omit [IsStrictlyGradedComm 𝒜] in
/-- The homogeneous elements of positive degree act by zero on the DG module $H_0(P\langle
X\rangle)$. -/
theorem _root_.DividedPowers.TateResolution.zerothHomologyModule_op_smul_eq_zero_of_mem
    {d : A →ₗ[R] A} [IsDifferentialGradedAlgebra 𝒜 d] {m : ℕ} (hm : 0 < m) {a : A} (ha : a ∈ 𝒜 m)
    (v : (zerothHomologyModule 𝒜 d).M) : MulOpposite.op a • v = 0 :=
  op_smul_eq_zero_of_mem hm ha v

end DividedPowers.TateResolution.GradedDividedPowerPolynomial
