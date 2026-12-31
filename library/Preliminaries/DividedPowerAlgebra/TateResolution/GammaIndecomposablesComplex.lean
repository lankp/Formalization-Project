/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZero
public import Preliminaries.DividedPowerAlgebra.TateResolution.StageDecomposition
public import Preliminaries.CommutativeAlgebra.DirectSum.GradedSubmodule
public import Preliminaries.DividedPowerAlgebra.TateResolution.GammaIndecomposables
public import Preliminaries.Tags.Attribute

/-!
# The complex of Γ-indecomposables

Let `A = P⟨X⟩` be a graded divided power polynomial algebra over a commutative ring `P` with a
differential compatible with the divided powers, `J` the kernel of `P → S = H₀(P⟨X⟩)`.  This file
constructs the complex $\mathrm{Ind}^\gamma_PP\langle X\rangle$ of Γ-indecomposables ([Avr98,
Construction 6.2.5]), the quotient of $P\langle X\rangle$ by $P+JX+PX^{(\geqslant 2)}$, as a DG
module over $P\langle X\rangle$ on which $P\langle X\rangle$ acts through `S`, with its basis `X`
over `S`, and shows that the projection $\pi\colon P\langle X\rangle\to\mathrm{Ind}^\gamma_PP\langle
X\rangle$ is a chain Γ-derivation ([Avr98, proof of Lemma 6.2.6]).

## Main definitions

* `…GradedDividedPowerPolynomial.gammaIndecomposables`: the DG module
  $\mathrm{Ind}^\gamma_PP\langle X\rangle$.
* `…GradedDividedPowerPolynomial.gammaIndecomposablesMk`: the projection `π`.
* `…GradedDividedPowerPolynomial.gammaIndecomposablesEquiv`: the coordinates of an element of
  $\mathrm{Ind}^\gamma_PP\langle X\rangle$ in the basis `X` over `S = P/J`.

## Main results

* `…isGammaDerivation_gammaIndecomposablesMk`,
  `…gammaDerivationDifferential_gammaIndecomposablesMk`: `π` is a chain Γ-derivation of degree zero.
* `…gammaIndecomposables_op_smul_eq_zero_of_mem`: the elements of positive degree act by zero.

## Implementation notes

The submodule $P+JX+PX^{(\geqslant 2)}$ is `…GradedDividedPowerPolynomial.decomposables`.  It is not
stable under multiplication by $P\langle X\rangle$; the right action of `a` on the quotient is
multiplication by the coefficient $\varepsilon(a)\in P$ of `a`, for the projection `ε` onto the
coefficients (`…GradedDividedPowerPolynomial.coefficientProj`).  The conventions are those of the
module docstring of `GammaDerivation`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Construction 6.2.5 and Lemma 6.2.6.

## Tags

divided powers, derivation, Tate resolution, indecomposables
-/

@[expose] public section

universe u v w

open DifferentialGradedModule

namespace DividedPowers.TateResolution.GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [CommRing P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A} (G : GradedDividedPowerPolynomial 𝒜 γ ι)
  (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d]

/-! ### The quotient by the Γ-decomposables -/

/-- The coefficient of the variable `x_j` in the component of cohomological degree `k` of `b` is
the coefficient in `b` if $k=-|x_j|$, and zero otherwise. -/
theorem variableCoeffs_decompose (b : A) (k : ℤ) (j : G.Variable) :
    G.variableCoeffs (DirectSum.decompose (cohomologicalGrade 𝒜) b k : A) j =
      if k = -(G.varDegree j : ℤ) then G.variableCoeffs b j else 0 := by
  induction b using DirectSum.Decomposition.inductionOn (cohomologicalGrade 𝒜) with
  | zero => simp
  | @homogeneous q b =>
    have h0 (hq : q ≠ -(G.varDegree j : ℤ)) : G.variableCoeffs (b : A) j = 0 := by
      rcases eq_zero_or_exists_of_mem_cohomologicalGrade 𝒜 b.2 with hb | ⟨m, rfl, hm⟩
      · rw [hb, map_zero, Finsupp.zero_apply]
      · by_contra hne
        exact hq (by rw [G.varDegree_eq_of_variableCoeffs_ne_zero hm hne])
    by_cases hk : q = k
    · subst hk
      rw [DirectSum.decompose_of_mem_same _ b.2]
      split_ifs with h
      · rfl
      · exact h0 h
    · rw [DirectSum.decompose_of_mem_ne _ b.2 hk, map_zero, Finsupp.zero_apply]
      split_ifs with h
      · exact (h0 fun hq ↦ hk (hq.trans h.symm)).symm
      · rfl
  | add b b' hb hb' =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add, map_add,
      Finsupp.add_apply, Finsupp.add_apply, hb, hb']
    split_ifs
    · rfl
    · exact add_zero 0

/-- The submodule $P+JX+PX^{(\geqslant 2)}$ is homogeneous. -/
theorem decompose_mem_decomposables (k : ℤ) (b : A) (hb : b ∈ G.decomposables d) :
    (DirectSum.decompose (cohomologicalGrade 𝒜) b k : A) ∈ G.decomposables d := by
  refine G.mem_decomposables.2 fun j ↦ ?_
  rw [variableCoeffs_decompose]
  split_ifs
  · exact G.mem_decomposables.1 hb j
  · exact Ideal.zero_mem _

/-- The submodule $P+JX+PX^{(\geqslant 2)}$ is stable under the right multiplication by the
coefficients. -/
theorem mul_coefficient_mem_decomposables {b : A} (hb : b ∈ G.decomposables d) (p : P) :
    b * ι p ∈ G.decomposables d :=
  G.coefficient_mul_comm p b ▸ G.coefficient_mul_mem_decomposables d p hb

/-- The multiples of an element by the coefficients in `J` are Γ-decomposable. -/
theorem mul_coefficient_mem_decomposables_of_mem (b : A) {p : P} (hp : p ∈ G.boundaryIdeal d) :
    b * ι p ∈ G.decomposables d := by
  refine G.mem_decomposables.2 fun j ↦ ?_
  rw [variableCoeffs_mul_coefficient, Finsupp.smul_apply, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ hp

/-- The right action of `P⟨X⟩` on the quotient by the Γ-decomposables: an element acts as the
multiplication by its coefficient $\varepsilon(a)\in P$. -/
@[reducible]
noncomputable def gammaIndecomposablesRightModule : Module Aᵐᵒᵖ (A ⧸ G.decomposables d) where
  smul a v := (G.decomposables d).mapQ (G.decomposables d)
    (LinearMap.mulRight R (ι (G.coefficientProj a.unop)))
    (fun _ hb ↦ G.mul_coefficient_mem_decomposables d hb _) v
  one_smul v := by
    induction v using Submodule.Quotient.induction_on with
    | H b => exact congrArg (Submodule.Quotient.mk (p := G.decomposables d)) (by simp)
  mul_smul a a' v := by
    induction v using Submodule.Quotient.induction_on with
    | H b =>
      exact congrArg (Submodule.Quotient.mk (p := G.decomposables d))
        (by simp [mul_assoc])
  smul_zero a := map_zero _
  smul_add a := map_add _
  add_smul a a' v := by
    induction v using Submodule.Quotient.induction_on with
    | H b => exact congrArg (Submodule.Quotient.mk (p := G.decomposables d)) (by simp [mul_add])
  zero_smul v := by
    induction v using Submodule.Quotient.induction_on with
    | H b => exact congrArg (Submodule.Quotient.mk (p := G.decomposables d)) (by simp)

attribute [local instance] gammaIndecomposablesRightModule

/-- The right action of `a` on the class of `b` is the class of $b\,\varepsilon(a)$. -/
theorem op_smul_mk_decomposables (a b : A) :
    MulOpposite.op a • (Submodule.Quotient.mk b : A ⧸ G.decomposables d) =
      Submodule.Quotient.mk (b * ι (G.coefficientProj a)) :=
  rfl

/-- The right action of `P⟨X⟩` on the quotient by the Γ-decomposables is compatible with the action
of the ground ring. -/
theorem isScalarTower_decomposables : IsScalarTower R Aᵐᵒᵖ (A ⧸ G.decomposables d) :=
  ⟨fun r a v ↦ by
    induction v using Submodule.Quotient.induction_on with
    | H b =>
      exact congrArg (Submodule.Quotient.mk (p := G.decomposables d))
        (by rw [MulOpposite.unop_smul, map_smul, map_smul]; exact mul_smul_comm r _ _)⟩

include G in
/-- The differential commutes with the right multiplication by the coefficients. -/
theorem d_mul_coefficient (b : A) (p : P) : d (b * ι p) = d b * ι p := by
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i b =>
    rw [IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) (d := d) b.2 (G.coefficient_mem p),
      IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := d) (G.coefficient_mem p), mul_zero,
      smul_zero, add_zero]
  | add b b' hb hb' => rw [add_mul, map_add, hb, hb', map_add, add_mul]

/-- The Leibniz rule for the differential induced on the quotient by the Γ-decomposables. -/
theorem mk_decomposables_d_mul (b a : A) (n : ℤ) :
    (Submodule.Quotient.mk (d (b * ι (G.coefficientProj a))) : A ⧸ G.decomposables d) =
      MulOpposite.op a • (Submodule.Quotient.mk (d b) : A ⧸ G.decomposables d) +
        (n.negOnePow : ℤ) • MulOpposite.op (d a) •
          (Submodule.Quotient.mk b : A ⧸ G.decomposables d) := by
  have h : MulOpposite.op (d a) • (Submodule.Quotient.mk b : A ⧸ G.decomposables d) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2
      (G.mul_coefficient_mem_decomposables_of_mem d b (G.coefficientProj_d_mem_boundaryIdeal d a))
  rw [h, smul_zero, add_zero, G.d_mul_coefficient, op_smul_mk_decomposables]

/-- The coefficients of the variables modulo `J`. -/
noncomputable def variableCoeffsModBoundary : A →ₗ[R] (G.Variable →₀ P ⧸ G.boundaryIdeal d) :=
  Finsupp.mapRange.linearMap ((G.boundaryIdeal d).mkQ.restrictScalars R) ∘ₗ G.variableCoeffs

/-- Every family of coefficients modulo `J` is the family of coefficients at the variables of an
element of `P⟨X⟩`. -/
theorem variableCoeffsModBoundary_surjective :
    Function.Surjective (G.variableCoeffsModBoundary d) := by
  intro c
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add c c' hc hc' =>
    obtain ⟨b, rfl⟩ := hc
    obtain ⟨b', rfl⟩ := hc'
    exact ⟨b + b', map_add _ _ _⟩
  | single j s =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective s
    refine ⟨G.generator j * ι p, ?_⟩
    rw [variableCoeffsModBoundary, LinearMap.comp_apply, variableCoeffs_mul_coefficient,
      variableCoeffs_generator, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
    rfl

variable [IsCompatibleWithDifferential γ d]

/-- **Construction 6.2.5** [Avr98], the complex of Γ-indecomposables
$\mathrm{Ind}^\gamma_PP\langle X\rangle$, as a DG module over $P\langle X\rangle$.

Source statement: "Let $J$ denote the kernel of the morphism $A\to S=H_0(A\langle X\rangle)$, and
let $X^{(\geqslant 2)}$ be the set of normal Γ-monomials $x_\mu^{(i_\mu)}\cdots x_\nu^{(i_\nu)}$
that are decomposable, that is, satisfy $i_\mu+\cdots+i_\nu\geq 2$. It is clear that
$A+JX+AX^{(\geqslant 2)}$ is a DG submodule of $A\langle X\rangle$ over $A$, hence the projection
$\pi\colon A\langle X\rangle\to A\langle X\rangle/(A+JX+AX^{(\geqslant 2)})$ defines a complex of
free $S$–modules $\mathrm{Ind}^\gamma_AA\langle X\rangle\colon\ \cdots\to
SX_{n+1}\xrightarrow{\delta_{n+1}}SX_n\to\cdots$."

The complex is the quotient of `P⟨X⟩` by `decomposables`, with the induced grading and differential.
$P\langle X\rangle$ acts on it through $S$: an element `a` acts as the multiplication by its
coefficient $\varepsilon(a)\in P$, and `J` acts by zero. The projection `π` is
`gammaIndecomposablesMk`, and the basis `X` over `S = P/J` is `gammaIndecomposablesEquiv`. The
variables have positive degree. The print's `A` is `P` and its $A\langle X\rangle$ is `A`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. -/
@[paper Avr98 "6.2.5" "(the complex), coefficients in degree 0, variables in positive degree"]
noncomputable def gammaIndecomposables :
    DifferentialGradedModule.{u, w, w} (regradedDifferentialGradedAlgebra 𝒜 d) :=
  { M := A ⧸ G.decomposables d
    rmodule := G.gammaIndecomposablesRightModule d
    isScalarTower := G.isScalarTower_decomposables d
    grading := Submodule.quotientGrading (cohomologicalGrade 𝒜) (G.decomposables d)
    decomposition := Submodule.quotientGrading.decomposition _ _ (G.decompose_mem_decomposables d)
    smul_mem := by
      rintro n m - a ⟨b, hb, rfl⟩ ha
      by_cases hm : m = 0
      · subst hm
        refine ⟨b * ι (G.coefficientProj a), ?_, rfl⟩
        exact SetLike.mul_mem_graded hb (by
          rw [cohomologicalGrade_zero]
          exact G.coefficient_mem _)
      · have h : b * ι (G.coefficientProj a) = 0 := by
          rw [G.coefficientProj_of_mem_cohomologicalGrade hm ha, map_zero, mul_zero]
        exact ⟨0, zero_mem _, congrArg (Submodule.Quotient.mk (p := G.decomposables d)) h.symm⟩
    d := (G.decomposables d).mapQ (G.decomposables d) d fun _ ↦ G.d_mem_decomposables d
    d_comp_d := by
      ext b
      exact congrArg (Submodule.Quotient.mk (p := G.decomposables d))
        (IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜) b)
    d_mem := by
      rintro n - ⟨b, hb, rfl⟩
      exact ⟨d b, d_mem_cohomologicalGrade 𝒜 d hb, rfl⟩
    leibniz := by
      rintro n m - a ⟨b, hb, rfl⟩ -
      exact G.mk_decomposables_d_mul d b a n }

/-! ### The projection -/

/-- The projection $\pi\colon P\langle X\rangle\to\mathrm{Ind}^\gamma_PP\langle X\rangle$ onto the
quotient by $P+JX+PX^{(\geqslant 2)}$ ([Avr98, Construction 6.2.5]). -/
noncomputable def gammaIndecomposablesMk : A →ₗ[R] (G.gammaIndecomposables d).M :=
  (G.decomposables d).mkQ

/-- The projection `π` is surjective. -/
theorem gammaIndecomposablesMk_surjective : Function.Surjective (G.gammaIndecomposablesMk d) :=
  Submodule.mkQ_surjective _

/-- The kernel of `π` consists of the Γ-decomposable elements. -/
theorem gammaIndecomposablesMk_eq_zero_iff {b : A} :
    G.gammaIndecomposablesMk d b = 0 ↔ b ∈ G.decomposables d :=
  Submodule.Quotient.mk_eq_zero _

/-- Two elements have the same class in the Γ-indecomposables exactly when their coefficients at
the variables agree modulo `J`. -/
theorem gammaIndecomposablesMk_eq_iff {b b' : A} :
    G.gammaIndecomposablesMk d b = G.gammaIndecomposablesMk d b' ↔
      ∀ j, G.variableCoeffs b j - G.variableCoeffs b' j ∈ G.boundaryIdeal d := by
  rw [← sub_eq_zero, ← map_sub, gammaIndecomposablesMk_eq_zero_iff, mem_decomposables]
  exact forall_congr' fun j ↦ by rw [map_sub, Finsupp.sub_apply]

/-- The right action of `a` on `π(b)` is $\pi(b\,\varepsilon(a))$. -/
theorem op_smul_gammaIndecomposablesMk (a b : A) :
    MulOpposite.op a • G.gammaIndecomposablesMk d b =
      G.gammaIndecomposablesMk d (b * ι (G.coefficientProj a)) :=
  rfl

/-- The projection `π` commutes with the differentials. -/
theorem gammaIndecomposables_d_mk (b : A) :
    (G.gammaIndecomposables d).d (G.gammaIndecomposablesMk d b) =
      G.gammaIndecomposablesMk d (d b) :=
  rfl

/-- The pieces of the grading of the Γ-indecomposables are the images of those of `P⟨X⟩`. -/
theorem gammaIndecomposables_grading (k : ℤ) :
    (G.gammaIndecomposables d).grading k =
      (cohomologicalGrade 𝒜 k).map (G.gammaIndecomposablesMk d) :=
  rfl

/-- The elements of positive degree act by zero on the Γ-indecomposables, which form a complex of
modules over `S = H₀(P⟨X⟩)`. -/
theorem gammaIndecomposables_op_smul_eq_zero_of_mem (m : ℕ) (a : A) (hm : 0 < m) (ha : a ∈ 𝒜 m)
    (v : (G.gammaIndecomposables d).M) : MulOpposite.op a • v = 0 := by
  obtain ⟨b, rfl⟩ := G.gammaIndecomposablesMk_surjective d v
  rw [op_smul_gammaIndecomposablesMk, G.coefficientProj_of_mem hm.ne' ha, map_zero, mul_zero,
    map_zero]

/-- The coefficient of `x` is zero unless `x` has degree zero, so the sign $(-1)^{ij}$ has no effect
on it. -/
private theorem neg_one_pow_smul_coefficientProj_smul {i : ℕ} (j : ℕ) {x : A} (hx : x ∈ 𝒜 i)
    {M : Type*} [AddCommGroup M] [Module R M] [Module P M] (v : M) :
    (-1 : R) ^ (i * j) • G.coefficientProj x • v = G.coefficientProj x • v := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Nat.zero_mul, pow_zero, one_smul]
  · rw [G.coefficientProj_of_mem hi.ne' hx, zero_smul, smul_zero]

/-- The projection `π` is a Γ-derivation of degree zero ([Avr98, proof of Lemma 6.2.6]: "The
canonical projection $A\langle X\rangle\to\mathrm{Ind}^\gamma_AA\langle X\rangle$ is an $A$–linear
chain Γ-derivation"). -/
theorem isGammaDerivation_gammaIndecomposablesMk :
    G.IsGammaDerivation (G.gammaIndecomposables d).grading 0 (G.gammaIndecomposablesMk d) where
  map_coefficient p := by
    refine (G.gammaIndecomposablesMk_eq_zero_iff d).2 (G.mem_decomposables.2 fun j ↦ ?_)
    rw [variableCoeffs_coefficient]
    exact Ideal.zero_mem _
  map_mem {m x} hx := by
    rw [sub_zero]
    exact ⟨x, by rwa [SetLike.mem_coe, cohomologicalGrade_neg_natCast], rfl⟩
  map_mul {i j x y} hx hy := by
    rw [op_smul_gammaIndecomposablesMk, op_smul_gammaIndecomposablesMk, ← map_smul, ← map_add,
      gammaIndecomposablesMk_eq_iff]
    intro k
    rw [map_add, map_smul, variableCoeffs_mul, variableCoeffs_mul_coefficient,
      variableCoeffs_mul_coefficient, G.neg_one_pow_smul_coefficientProj_smul j hx, sub_self]
    exact Ideal.zero_mem _
  map_dpow_generator j hj k hk := by
    rw [op_smul_gammaIndecomposablesMk, gammaIndecomposablesMk_eq_iff]
    intro i
    have hx := G.generator_mem_positiveEvenPart hj
    rcases (Nat.one_le_iff_ne_zero.2 hk).eq_or_lt with rfl | h2
    · rw [γ.dpow_one hx, Nat.sub_self, γ.dpow_zero hx, map_one, map_one, mul_one,
        sub_self]
      exact Ideal.zero_mem _
    · rw [G.variableCoeffs_dpow_generator j hj h2, variableCoeffs_mul_coefficient,
        G.coefficientProj_of_mem (Nat.mul_ne_zero (by lia) (G.varDegree_pos j).ne')
          (G.dpow_generator_mem_grade hj (k - 1)), zero_smul, sub_self]
      exact Ideal.zero_mem _

/-- The Γ-derivation `π` commutes with the differentials: it is a chain Γ-derivation
([Avr98, proof of Lemma 6.2.6]). -/
theorem gammaDerivationDifferential_gammaIndecomposablesMk :
    gammaDerivationDifferential d (G.gammaIndecomposables d) 0
      (G.gammaIndecomposablesMk d) = 0 := by
  ext b
  rw [gammaDerivationDifferential_apply, gammaIndecomposables_d_mk,
    DifferentialGraded.gradedSign_zero, one_smul, sub_self, LinearMap.zero_apply]

/-! ### The basis `X` over `S` -/

/-- **The basis of the complex of Γ-indecomposables** ([Avr98, Construction 6.2.5]): "a complex of
free $S$–modules" with $\mathrm{Ind}^\gamma_AA\langle X\rangle_n=SX_n$.  The element `π(b)` has the
coordinate $c_x(b)$ modulo `J` at the variable `x`. -/
noncomputable def gammaIndecomposablesEquiv :
    (G.gammaIndecomposables d).M ≃ₗ[R] (G.Variable →₀ P ⧸ G.boundaryIdeal d) :=
  (Submodule.quotEquivOfEq _ _ (by
    ext b
    rw [LinearMap.mem_ker, mem_decomposables, DFunLike.ext_iff]
    exact forall_congr' fun j ↦ (Ideal.Quotient.eq_zero_iff_mem).symm)).trans
    ((G.variableCoeffsModBoundary d).quotKerEquivOfSurjective
      (G.variableCoeffsModBoundary_surjective d))

/-- The coordinate of `π(b)` at the variable `x_j` is $c_j(b)$ modulo `J`. -/
theorem gammaIndecomposablesEquiv_mk (b : A) (j : G.Variable) :
    G.gammaIndecomposablesEquiv d (G.gammaIndecomposablesMk d b) j =
      Ideal.Quotient.mk (G.boundaryIdeal d) (G.variableCoeffs b j) :=
  rfl

/-- The coordinates are linear over `S`: the action of `a` is the multiplication by the class of
$\varepsilon(a)$ in `S = P/J`. -/
theorem gammaIndecomposablesEquiv_op_smul (a : A) (v : (G.gammaIndecomposables d).M) :
    G.gammaIndecomposablesEquiv d (MulOpposite.op a • v) =
      Ideal.Quotient.mk (G.boundaryIdeal d) (G.coefficientProj a) •
        G.gammaIndecomposablesEquiv d v := by
  obtain ⟨b, rfl⟩ := G.gammaIndecomposablesMk_surjective d v
  ext j
  rw [op_smul_gammaIndecomposablesMk, gammaIndecomposablesEquiv_mk, Finsupp.smul_apply,
    gammaIndecomposablesEquiv_mk, variableCoeffs_mul_coefficient, Finsupp.smul_apply, smul_eq_mul,
    smul_eq_mul, map_mul]

/-- The class of the variable `x_j` is the `j`-th element of the basis. -/
theorem gammaIndecomposablesEquiv_mk_generator (j : G.Variable) :
    G.gammaIndecomposablesEquiv d (G.gammaIndecomposablesMk d (G.generator j)) =
      Finsupp.single j 1 := by
  classical
  ext i
  rw [gammaIndecomposablesEquiv_mk, variableCoeffs_generator, Finsupp.single_apply,
    Finsupp.single_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _

end DividedPowers.TateResolution.GradedDividedPowerPolynomial
