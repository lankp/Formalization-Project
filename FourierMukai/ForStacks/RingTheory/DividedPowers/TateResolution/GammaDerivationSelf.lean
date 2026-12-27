/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.GammaDerivationLiftIndecomposables
public import FourierMukai.Tags.Attribute

/-!
# Chain Γ-derivations of a graded divided power polynomial algebra with prescribed values

Let `A = P⟨X⟩` be a graded divided power polynomial algebra over a commutative ring `P` with a
differential compatible with the divided powers, acyclic in positive degrees, and let `J` be the
kernel of `P → S = H₀(P⟨X⟩)`.  This file constructs chain Γ-derivations
$\vartheta\colon P\langle X\rangle\to P\langle X\rangle$ of degree $-n$ with prescribed values
in `P` on the variables of degree `n`, and shows that such a derivation is determined, up to the
differential of a Γ-derivation, by the classes modulo `J` of its values on these variables.

## Main definitions

* `…GradedDividedPowerPolynomial.variableForm`: the map $b\mapsto\sum_{x\in X_n}r_x\,c_x(b)$.

## Main results

* `…GradedDividedPowerPolynomial.exists_homogeneousMap_gammaIndecomposables_zerothHomologyModule`:
  chain maps on the complex of Γ-indecomposables with values in `S`.
* `…GradedDividedPowerPolynomial.exists_isGammaDerivation_self_of_chain`: a family $r_x\in P$,
  $x\in X_n$, with $\sum_xr_x\,c_x(\partial x')\in J$ for all $x'\in X_{n+1}$ is the family of
  values on $X_n$ of a chain Γ-derivation of degree $-n$.
* `…GradedDividedPowerPolynomial.exists_isGammaDerivation_self_generator`: a chain Γ-derivation
  with value `1` on a variable `x` and `0` on the other variables of the same degree, when the
  coefficients of `x` in the differentials of the variables of the next degree lie in `J`.
* `…GradedDividedPowerPolynomial.exists_isGammaDerivation_self_sub_eq_differential`: two chain
  Γ-derivations of degree $-n$ whose values on $X_n$ agree modulo `J` differ by the differential
  of a Γ-derivation.

## Implementation notes

The target is `P⟨X⟩` acting on itself on the right, the module `A` with the pieces
`cohomologicalGrade 𝒜`; the chain condition is written out as
$\partial\circ\vartheta=(-1)^n\vartheta\circ\partial$.  The acyclicity in positive degrees is the
hypothesis `hexact`, under which the augmentation $P\langle X\rangle\to S$ is a quasi-isomorphism.
The coefficients $c_x(b)$ are `…GradedDividedPowerPolynomial.variableCoeffs`, and the ideal `J` is
`…GradedDividedPowerPolynomial.boundaryIdeal`.  The statements are obtained from [Avr98, Lemma
6.2.6] for $U=A\langle X\rangle$ and $V=S$, applied to the chain map $\mathrm{Ind}^\gamma_PP\langle
X\rangle\to S$ with values the classes of the $r_x$ on the variables of degree `n`.  The conventions
are those of the module docstring of `GammaDerivation`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Section 6.2.

## Tags

divided powers, derivation, Tate resolution, indecomposables
-/

@[expose] public section

universe u v w

open CategoryTheory DifferentialGradedModule

namespace DividedPowers.TateResolution.GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [CommRing P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A} (G : GradedDividedPowerPolynomial 𝒜 γ ι)
  (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d]

/-- A variable `x` whose coefficient in the differential of a variable `x'` is nonzero has
degree $|x'|-1$. -/
theorem varDegree_add_one_eq_of_variableCoeffs_d_generator_ne_zero {j j' : G.Variable}
    (h : G.variableCoeffs (d (G.generator j')) j ≠ 0) :
    G.varDegree j + 1 = G.varDegree j' := by
  obtain ⟨m, hm⟩ : ∃ m, G.varDegree j' = m + 1 :=
    ⟨G.varDegree j' - 1, by have := G.varDegree_pos j'; lia⟩
  have hd : d (G.generator j') ∈ 𝒜 m :=
    IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (d := d) (hm ▸ G.generator_mem_grade j')
  rw [G.varDegree_eq_of_variableCoeffs_ne_zero hd h, hm]

variable [IsCompatibleWithDifferential γ d]

/-! ### The form with prescribed values on the variables of one degree -/

/-- The map $P\langle X\rangle\to P$, $b\mapsto\sum_{x\in X_n}r_x\,c_x(b)$, for a family $r_x\in P$
indexed by the variables; $c_x(b)$ is the coefficient of `x` in `b`. -/
noncomputable def variableForm (n : ℕ) (r : G.Variable → P) : A →ₗ[R] P :=
  Finsupp.lsum R (fun j ↦ LinearMap.mulLeft R (if G.varDegree j = n then r j else 0)) ∘ₗ
    G.variableCoeffs

variable {n : ℕ} {r : G.Variable → P}

/-- The value of `variableForm` at `b` is the sum of $r_x\,c_x(b)$ over the variables `x` of degree
`n`, where $c_x(b)$ is the coefficient of `x` in `b`. -/
theorem variableForm_apply (b : A) : G.variableForm n r b =
    (G.variableCoeffs b).sum fun j p ↦ (if G.varDegree j = n then r j else 0) * p :=
  rfl

/-- The value on a variable `x` is $r_x$ if `x` has degree `n`, and zero otherwise. -/
theorem variableForm_generator (j : G.Variable) :
    G.variableForm n r (G.generator j) = if G.varDegree j = n then r j else 0 := by
  rw [variableForm_apply, variableCoeffs_generator, Finsupp.sum_single_index (mul_zero _), mul_one]

omit [IsCompatibleWithDifferential γ d] in
/-- The form maps the decomposable elements to the ideal `J`, which is `boundaryIdeal`. -/
theorem variableForm_mem_boundaryIdeal {b : A} (hb : b ∈ G.decomposables d) :
    G.variableForm n r b ∈ G.boundaryIdeal d := by
  rw [variableForm_apply]
  exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (G.mem_decomposables.1 hb j)

/-- The form is `P`-linear. -/
theorem variableForm_mul_coefficient (b : A) (p : P) :
    G.variableForm n r (b * ι p) = p * G.variableForm n r b := by
  rw [variableForm_apply, variableForm_apply, variableCoeffs_mul_coefficient,
    Finsupp.sum_smul_index fun _ ↦ mul_zero _, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ ↦ mul_left_comm _ _ _

/-- The form vanishes on the elements of degree different from `n`. -/
theorem variableForm_eq_zero_of_mem {i : ℤ} {b : A} (hb : b ∈ cohomologicalGrade 𝒜 i)
    (hi : i + n ≠ 0) : G.variableForm n r b = 0 := by
  classical
  rw [variableForm_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hc := G.variableCoeffs_decompose b i j
  rw [DirectSum.decompose_of_mem_same _ hb] at hc
  change (if G.varDegree j = n then r j else 0) * G.variableCoeffs b j = 0
  split_ifs with hj
  · rw [hc, ite_eq_right (by lia), mul_zero]
  · exact zero_mul _

omit [IsCompatibleWithDifferential γ d] in
/-- The class in `S` of the value of the form on an element of cohomological degree `i` has degree
`i + n`. -/
theorem zerothHomologyMk_variableForm_mem_grading {i : ℤ} {b : A}
    (hb : b ∈ cohomologicalGrade 𝒜 i) :
    zerothHomologyMk 𝒜 d (ι (G.variableForm n r b)) ∈
      (zerothHomologyModule 𝒜 d).grading (i + n) := by
  rw [zerothHomologyModule_grading]
  by_cases hi : i + n = 0
  · rw [hi]
    exact mem_zerothHomologyGrade_zero _
  · rw [G.variableForm_eq_zero_of_mem hb hi, map_zero, map_zero]
    exact Submodule.zero_mem _

/-- If $\sum_xr_x\,c_x(\partial x')$ lies in the ideal `J`, which is `boundaryIdeal`, for every
variable `x'` of degree `n + 1`, then the form maps every boundary to `J`. -/
theorem variableForm_d_mem_boundaryIdeal
    (hr : ∀ j', G.varDegree j' = n + 1 →
      ((G.variableCoeffs (d (G.generator j'))).sum fun j p ↦ r j * p) ∈ G.boundaryIdeal d)
    (b : A) : G.variableForm n r (d b) ∈ G.boundaryIdeal d := by
  classical
  refine G.map_mem_of_forall_generator_mem (I := G.boundaryIdeal d) (F := G.variableForm n r ∘ₗ d)
    (fun m k x y hx hy ↦ ?_) (fun p ↦ ?_) (fun j' ↦ ?_) (fun j hj k hk ↦ ?_) b
  · have h := G.variableForm_mem_boundaryIdeal (n := n) (r := r) d
        (b := d (x * y) - (d x * ι (G.coefficientProj y) + d y * ι (G.coefficientProj x)))
        (G.mem_decomposables.2 fun j ↦ by
          have := G.variableCoeffs_d_mul_sub_mem d hx hy j
          simpa only [map_sub, map_add, variableCoeffs_mul_coefficient, Finsupp.sub_apply,
            Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using this)
    rwa [map_sub, map_add, variableForm_mul_coefficient, variableForm_mul_coefficient] at h
  · rw [LinearMap.comp_apply,
      IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := d) (G.coefficient_mem p), map_zero]
    exact Ideal.zero_mem _
  · rw [LinearMap.comp_apply, variableForm_apply]
    have hdeg (j : G.Variable) (hj : j ∈ (G.variableCoeffs (d (G.generator j'))).support) :=
      G.varDegree_add_one_eq_of_variableCoeffs_d_generator_ne_zero d
        (Finsupp.mem_support_iff.1 hj)
    by_cases h : G.varDegree j' = n + 1
    · convert hr j' h using 1
      exact Finsupp.sum_congr fun j hj ↦ by rw [ite_eq_left (by have := hdeg j hj; lia)]
    · refine Ideal.sum_mem _ fun j hj ↦ ?_
      have hjn : G.varDegree j ≠ n := by have := hdeg j hj; lia
      simp only [ite_eq_right hjn, zero_mul, Ideal.zero_mem]
  · rw [LinearMap.comp_apply, variableForm_apply, G.variableCoeffs_d_dpow_generator d j hj hk,
      Finsupp.sum_zero_index]
    exact Ideal.zero_mem _

/-- **Chain maps on the complex of Γ-indecomposables with values in `S`** ([Avr98, proof of
Proposition 6.2.7]: "the homomorphism of $S$–modules $\xi_n\colon SX_n\to S$ […] extends to a
morphisms of complexes $\mathrm{Ind}^\gamma_AA\langle X\rangle\to S$").  Let $r_x\in P$, $x\in X_n$,
be such that $\sum_xr_x\,c_x(\partial x')$ lies in `J` for every variable `x'` of degree `n + 1`.
Then there is a chain map $\xi\colon\mathrm{Ind}^\gamma_PP\langle X\rangle\to S$ of degree $-n$
whose value on a variable `x` of degree `n` is the class of $r_x$; it vanishes on the other
variables. -/
theorem exists_homogeneousMap_gammaIndecomposables_zerothHomologyModule (n : ℕ)
    (r : G.Variable → P)
    (hr : ∀ j', G.varDegree j' = n + 1 →
      ((G.variableCoeffs (d (G.generator j'))).sum fun j p ↦ r j * p) ∈ G.boundaryIdeal d) :
    ∃ ξ : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaIndecomposables d)
        (zerothHomologyModule 𝒜 d) n,
      homogeneousMapDifferential _ ξ = 0 ∧
        (∀ j, G.varDegree j = n →
          ξ.1 (G.gammaIndecomposablesMk d (G.generator j)) = zerothHomologyMk 𝒜 d (ι (r j))) ∧
        ∀ j, G.varDegree j ≠ n → ξ.1 (G.gammaIndecomposablesMk d (G.generator j)) = 0 := by
  let F := G.variableForm n r
  let ξ : (G.gammaIndecomposables d).M →ₗ[R] (zerothHomologyModule 𝒜 d).M :=
    (G.decomposables d).liftQ (zerothHomologyMk 𝒜 d ∘ₗ ι.toLinearMap ∘ₗ F) fun b hb ↦
      (G.zerothHomologyMk_coefficient_eq_zero_iff d).2 (G.variableForm_mem_boundaryIdeal d hb)
  have hξ (b : A) : ξ (G.gammaIndecomposablesMk d b) = zerothHomologyMk 𝒜 d (ι (F b)) := rfl
  have hξg (j : G.Variable) : ξ (G.gammaIndecomposablesMk d (G.generator j)) =
      zerothHomologyMk 𝒜 d (ι (if G.varDegree j = n then r j else 0)) :=
    congrArg (fun p ↦ zerothHomologyMk 𝒜 d (ι p)) (G.variableForm_generator j)
  refine ⟨⟨ξ, ?_, fun a v ↦ ?_⟩, Subtype.ext (LinearMap.ext fun v ↦ ?_),
    fun j hj ↦ (hξg j).trans (by rw [ite_eq_left hj]),
    fun j hj ↦ (hξg j).trans (by rw [ite_eq_right hj, map_zero, map_zero]; rfl)⟩
  · rintro i _ ⟨b, hb, rfl⟩
    exact G.zerothHomologyMk_variableForm_mem_grading d hb
  · obtain ⟨b, rfl⟩ := G.gammaIndecomposablesMk_surjective d v
    have h1 : ξ (MulOpposite.op (α := A) a • G.gammaIndecomposablesMk d b) =
        zerothHomologyMk 𝒜 d (ι (F b) * ι (G.coefficientProj a)) := by
      refine (congrArg ξ (G.op_smul_gammaIndecomposablesMk d a b)).trans ?_
      rw [hξ, variableForm_mul_coefficient, mul_comm, map_mul]
    exact h1.trans (G.op_smul_eq_op_coefficient_coefficientProj_smul d (fun m a hm ha v ↦
      zerothHomologyModule_op_smul_eq_zero_of_mem hm ha v) a (zerothHomologyMk 𝒜 d (ι (F b)))).symm
  · obtain ⟨b, rfl⟩ := G.gammaIndecomposablesMk_surjective d v
    have h0 : ξ (G.gammaIndecomposablesMk d (d b)) = 0 :=
      (hξ _).trans ((G.zerothHomologyMk_coefficient_eq_zero_iff d).2
        (G.variableForm_d_mem_boundaryIdeal d hr b))
    change 0 - DifferentialGraded.gradedSign R (n : ℤ) • ξ (G.gammaIndecomposablesMk d (d b)) = 0
    rw [h0, smul_zero, sub_zero]

/-- **Proposition 6.2.7** [Avr98]. Chain Γ-derivations of `P⟨X⟩` with prescribed values on the
variables of one degree.

Source statement: "Assume that $A\langle X\rangle\to S$ is a quasi-isomorphism. If $x\in
X_n\subset\mathrm{Ind}^\gamma_AA\langle X\rangle$ is such that $\bar x=x\in
X_n+\delta_{n+1}(X_{n+1})$ generates a free direct summand of $\operatorname{Coker}\delta_{n+1}$,
then there is an $A$-linear chain Γ-derivation $\vartheta\colon A\langle X\rangle\to A\langle
X\rangle$ of degree $-n$, with $\vartheta(x)=1$ and $\vartheta(X_n\smallsetminus\{x\})=0$."

The Lean statement: let $P\langle X\rangle$ be acyclic in positive degrees and let $r_x\in P$,
$x\in X_n$, be such that $\sum_{x\in X_n}r_x\,c_x(\partial x')$ lies in `J` for every variable `x'`
of degree `n + 1`, for $c_x$ the coefficient of `x`; that is, the classes $\bar r_x\in S$ define an
`S`-linear form on $\operatorname{Coker}\delta_{n+1}$. Then there is a chain Γ-derivation
$\vartheta\colon P\langle X\rangle\to P\langle X\rangle$ of degree $-n$ with $\vartheta(x)=r_x$ for
all $x\in X_n$. The case of the values $1$ at one variable `x` and $0$ at the others, when every
$c_x(\partial x')$ lies in `J`, is `exists_isGammaDerivation_self_generator`. The print's `A` is
`P` and its $A\langle X\rangle$ is `A`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.7" "coefficients in degree 0, variables in positive degree"]
theorem exists_isGammaDerivation_self_of_chain
    (hexact : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → d a = 0 → ∃ b ∈ 𝒜 (m + 1), d b = a) (n : ℕ)
    (r : G.Variable → P)
    (hr : ∀ j', G.varDegree j' = n + 1 →
      ((G.variableCoeffs (d (G.generator j'))).sum fun j p ↦ r j * p) ∈ G.boundaryIdeal d) :
    ∃ ϑ : A →ₗ[R] A, G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ϑ ∧
      d ∘ₗ ϑ = DifferentialGraded.gradedSign R n • (ϑ ∘ₗ d) ∧
      ∀ j, G.varDegree j = n → ϑ (G.generator j) = ι (r j) := by
  obtain ⟨ξ, hξ, hξn, -⟩ :=
    G.exists_homogeneousMap_gammaIndecomposables_zerothHomologyModule d n r hr
  obtain ⟨ϑ, hϑ, hc, -, hgen⟩ :=
    G.exists_isGammaDerivation_comp_eq_comp_gammaIndecomposablesMk_of_generator d
      (U := regularModule (regradedDifferentialGradedAlgebra 𝒜 d))
      (fun k hk ↦ cohomologicalGrade_of_pos 𝒜 hk) (zerothHomologyAugmentation 𝒜 d)
      (zerothHomologyAugmentation_surjective 𝒜 d) (quasiIso_zerothHomologyAugmentation hexact) hξ
      (fun j ↦ ι (r j)) (fun j _ ↦ show ι (r j) ∈ cohomologicalGrade 𝒜 0 by
        rw [cohomologicalGrade_zero]
        exact G.coefficient_mem (r j)) fun j hj ↦ (hξn j hj).symm
  exact ⟨ϑ, hϑ, sub_eq_zero.1 hc, hgen⟩

/-- **A chain Γ-derivation dual to a variable.**  Let $P\langle X\rangle$ be acyclic in positive
degrees and let `x` be a variable of degree `n` whose coefficient $c_x(\partial x')$ in the
differential of every variable `x'` of degree `n + 1` lies in `J`.  Then there is a chain
Γ-derivation $\vartheta\colon P\langle X\rangle\to P\langle X\rangle$ of degree $-n$ with
$\vartheta(x)=1$ and $\vartheta(X_n\smallsetminus\{x\})=0$. -/
theorem exists_isGammaDerivation_self_generator
    (hexact : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → d a = 0 → ∃ b ∈ 𝒜 (m + 1), d b = a)
    (j : G.Variable)
    (hj : ∀ j', G.varDegree j' = G.varDegree j + 1 →
      G.variableCoeffs (d (G.generator j')) j ∈ G.boundaryIdeal d) :
    ∃ ϑ : A →ₗ[R] A, G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree j : ℤ)) ϑ ∧
      d ∘ₗ ϑ = DifferentialGraded.gradedSign R (G.varDegree j) • (ϑ ∘ₗ d) ∧
      ϑ (G.generator j) = 1 ∧
      ∀ i, i ≠ j → G.varDegree i = G.varDegree j → ϑ (G.generator i) = 0 := by
  classical
  obtain ⟨ϑ, hϑ, hc, hgen⟩ := G.exists_isGammaDerivation_self_of_chain d hexact (G.varDegree j)
    (fun i ↦ if i = j then 1 else 0) fun j' hj' ↦ by
      have hsum : ((G.variableCoeffs (d (G.generator j'))).sum fun i p ↦
          (if i = j then 1 else 0) * p) = G.variableCoeffs (d (G.generator j')) j := by
        simp only [ite_mul, one_mul, zero_mul, Finsupp.sum_ite_self_eq']
      rw [hsum]
      exact hj j' hj'
  exact ⟨ϑ, hϑ, hc, (hgen j rfl).trans ((congrArg ι (ite_eq_left rfl)).trans (map_one ι)),
    fun i hi hdeg ↦ (hgen i hdeg).trans ((congrArg ι (ite_eq_right hi)).trans (map_zero ι))⟩

/-- **Lemma 6.3.3 (2)** [Avr98]. Uniqueness of chain Γ-derivations of `P⟨X⟩` up to the differential
of a Γ-derivation.

Source statement: "If $A\langle X\rangle$ is an acyclic closure of $k$ over $A$, then there exist
$A$–linear chain Γ-derivations $\vartheta_i\colon A\langle X\rangle\to A\langle X\rangle$ for
$i\ge1$, such that: (1) $\vartheta_i(x_h)=0$ for $|x_h|\le|x_i|$ and $h\ne i$, and
$\vartheta_i(x_h)=1$ for $h=i$. (2) Each $\vartheta_i$ is unique up to an $A$–linear Γ-derivation
homotopy. (3) When $I$ is an indexing sequence, $q$ is such that $i_j=0$ for $j>q$,
$\vartheta^I=\vartheta_q^{i_q}\cdots\vartheta_1^{i_1}$, and $H$ is an indexing sequence, then
$\vartheta^Ix^{(H)}=0$ for $H<I$ and $\vartheta^Ix^{(H)}=1$ for $H=I$."

The Lean statement: let $P\langle X\rangle$ be acyclic in positive degrees.  Two chain Γ-derivations
$\vartheta,\vartheta'\colon P\langle X\rangle\to P\langle X\rangle$ of degree $-n$ whose values on
the variables of degree `n` differ by elements of `J` differ by the differential of a Γ-derivation:
$\vartheta-\vartheta'=\partial\upsilon-(-1)^{n-1}\upsilon\partial$ for a Γ-derivation $\upsilon$ of
degree $-(n-1)$. The print's `A` is the ring `P`, in degree zero, and its $A\langle X\rangle$ is
`A`. -/
@[paper Avr98 "6.3.3" "(2), coefficients in degree 0"]
theorem exists_isGammaDerivation_self_sub_eq_differential
    (hexact : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → d a = 0 → ∃ b ∈ 𝒜 (m + 1), d b = a) {n : ℕ}
    {ϑ ϑ' : A →ₗ[R] A} (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ϑ)
    (h' : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ϑ')
    (hc : d ∘ₗ ϑ = DifferentialGraded.gradedSign R n • (ϑ ∘ₗ d))
    (hc' : d ∘ₗ ϑ' = DifferentialGraded.gradedSign R n • (ϑ' ∘ₗ d))
    (hJ : ∀ j, G.varDegree j = n →
      ∃ p ∈ G.boundaryIdeal d, ϑ (G.generator j) - ϑ' (G.generator j) = ι p) :
    ∃ υ : A →ₗ[R] A, G.IsGammaDerivation (cohomologicalGrade 𝒜) (-((n : ℤ) - 1)) υ ∧
      ϑ - ϑ' = d ∘ₗ υ - DifferentialGraded.gradedSign R ((n : ℤ) - 1) • (υ ∘ₗ d) := by
  have hβ : (zerothHomologyAugmentation 𝒜 d).toFun ∘ₗ ϑ =
      (zerothHomologyAugmentation 𝒜 d).toFun ∘ₗ ϑ' :=
    (IsGammaDerivation.comp_hom (U := regularModule _) (zerothHomologyAugmentation 𝒜 d)
      h).ext_of_generator (IsGammaDerivation.comp_hom (U := regularModule _) _ h') fun j ↦ by
      by_cases hj : G.varDegree j = n
      · obtain ⟨p, hp, hpe⟩ := hJ j hj
        exact sub_eq_zero.1 (((zerothHomologyMk 𝒜 d).map_sub _ _).symm.trans
          (hpe ▸ (G.zerothHomologyMk_coefficient_eq_zero_iff d).2 hp))
      · have hz : ∀ {ψ : A →ₗ[R] A}, G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ψ →
            zerothHomologyMk 𝒜 d (ψ (G.generator j)) = 0 := fun hψ ↦
          zerothHomologyMk_eq_zero_iff.2 (mem_zerothHomologyKernel_of_mem_cohomologicalGrade
            (by lia) (hψ.map_mem (G.generator_mem_grade j)))
        exact (hz h).trans (hz h').symm
  exact G.exists_isGammaDerivation_sub_eq_differential d (U := regularModule _)
    (zerothHomologyAugmentation 𝒜 d) (quasiIso_zerothHomologyAugmentation hexact) h h'
    (sub_eq_zero.2 hc) (sub_eq_zero.2 hc') hβ

end DividedPowers.TateResolution.GradedDividedPowerPolynomial
