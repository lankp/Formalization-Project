/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.GammaDerivationMinimality
import FourierMukai.Tags.Attribute

/-!
# Minimal Γ-indecomposables and minimal generation by the boundaries of the variables

Let `P` be a local ring with maximal ideal `𝔪` and residue field `k`, and let `A = P⟨X⟩` be a graded
divided power polynomial algebra over `P` with a differential compatible with the divided powers,
which is a resolution of `k`.  The complex of Γ-indecomposables is minimal, that is, the
coefficients of the variables in the boundaries of the variables lie in `𝔪`, if and only if for
every `n` the classes of the boundaries of the variables of degree `n + 1` minimally generate the
homology in degree `n` of $P\langle X_{\le n}\rangle$ (the ideal `𝔪` for `n = 0`): no $\partial x$
is a combination of the boundaries of the other variables of the same degree up to a boundary of
$P\langle X_{\le n}\rangle$.

## Main results

* `…GradedDividedPowerPolynomial.forall_d_generator_ne_iff_variableCoeffs_mem`: the equivalence.
* `…GradedDividedPowerPolynomial.exists_eq_sum_variableCoeffs_add`: a homogeneous element of degree
  `n` is a combination of the variables of degree `n` and an element of $P\langle X_{<n}\rangle$.

## Implementation notes

"`A` is a resolution of `k`" is the pair of hypotheses `hexact` and `hJ`, as in
`GammaDerivationMinimality`.  An element of $P\langle X_{<n}\rangle$ is an element of one of
AxiomMath's stages `G.stage V`, for a finite set `V` of variables of degree less than `n`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Section 6.3.

## Tags

divided powers, acyclic closure, indecomposables, minimal resolution
-/

universe u v w
open IsLocalRing

namespace DividedPowers.TateResolution.GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [CommRing P]
  [Algebra R P] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]
  [IsStrictlyGradedComm 𝒜] {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A}

section Stage
variable (G : GradedDividedPowerPolynomial 𝒜 γ ι)

/-- A homogeneous element of a stage is a combination of the normal monomials of its degree in the
variables of the stage. -/
theorem exists_stage_expansion [LinearOrder G.Variable] {V : Finset G.Variable} {n : ℕ} {y : A}
    (hy : y ∈ 𝒜 n) (hyV : y ∈ G.stage V) :
    ∃ c : (G.Variable →₀ ℕ) →₀ P,
      (∀ ν ∈ c.support, G.IsStageExponent V n ν) ∧ G.monomialSumMap c = y :=
  mem_repSubmodule_iff.1 (stageGrade_le_repSubmodule V n ⟨hy, hyV⟩)

/-- The coefficient of a variable in a combination of normal monomials. -/
theorem variableCoeffs_monomialSumMap [LinearOrder G.Variable] (c : (G.Variable →₀ ℕ) →₀ P)
    (j : G.Variable) :
    G.variableCoeffs (G.monomialSumMap c) j = c (Finsupp.single j 1) := by
  classical
  rw [monomialSumMap_apply, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  simp only [variableCoeffs_monomial_mul]
  exact (Finset.sum_eq_single (Finsupp.single j 1) (fun ν _ hν ↦ by simp [hν])
    fun h ↦ by simp [Finsupp.notMem_support_iff.1 h]).trans (by simp)

/-- The coefficient of a variable outside `V` in a homogeneous element of the stage on `V` is zero.
-/
theorem variableCoeffs_eq_zero_of_mem_stage {V : Finset G.Variable} {n : ℕ} {y : A}
    (hy : y ∈ 𝒜 n) (hyV : y ∈ G.stage V) {j : G.Variable} (hj : j ∉ V) :
    G.variableCoeffs y j = 0 := by
  obtain ⟨_, -⟩ := G.exists_linearOrder_monotone_varDegree
  obtain ⟨c, hc, rfl⟩ := G.exists_stage_expansion hy hyV
  rw [variableCoeffs_monomialSumMap]
  by_contra h
  exact hj ((hc _ (Finsupp.mem_support_iff.2 h)).2.2 (by simp))

/-- A homogeneous element of degree `n` lies in the stage on `V` if `V` contains the variables of
degree at most `n`. -/
theorem mem_stage_of_mem {V : Finset G.Variable} {n : ℕ} {y : A} (hy : y ∈ 𝒜 n)
    (hV : ∀ i, G.varDegree i ≤ n → i ∈ V) : y ∈ G.stage V := by
  obtain ⟨_, -⟩ := G.exists_linearOrder_monotone_varDegree
  obtain ⟨c, hc, rfl⟩ := exists_monomialSumMap_eq_of_mem (G := G) hy
  rw [monomialSumMap_apply]
  exact sum_mem fun ν hν ↦ mul_mem (monomial_mem_stage fun i hi ↦
    hV i ((varDegree_le_weight hi).trans (hc ν hν).2.le)) (G.coeff_mem_stage V _)

/-- A homogeneous element of degree `n` in which the coefficients of the variables vanish lies in
$P\langle X_{<n}\rangle$. -/
theorem exists_stage_of_variableCoeffs_eq_zero {n : ℕ} {y : A} (hy : y ∈ 𝒜 n)
    (h : G.variableCoeffs y = 0) :
    ∃ V : Finset G.Variable, (∀ i ∈ V, G.varDegree i < n) ∧ y ∈ G.stage V := by
  classical
  obtain ⟨_, -⟩ := G.exists_linearOrder_monotone_varDegree
  obtain ⟨c, hc, rfl⟩ := exists_monomialSumMap_eq_of_mem (G := G) hy
  refine ⟨c.support.biUnion Finsupp.support, fun i hi ↦ ?_, ?_⟩
  · obtain ⟨ν, hν, hiν⟩ := Finset.mem_biUnion.1 hi
    refine ((varDegree_le_weight hiν).trans (hc ν hν).2.le).lt_of_ne fun heq ↦ ?_
    have hw := weight_erase ν i
    rw [(hc ν hν).2, ← heq] at hw
    have hpos := G.varDegree_pos i
    have h1 : 1 ≤ ν i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hiν)
    have hνi : ν i = 1 := by nlinarith
    have he : G.weight (ν.erase i) = 0 := by rw [hνi] at hw; lia
    have hs : ν = Finsupp.single i 1 := by
      ext a
      rcases eq_or_ne a i with rfl | ha
      · simp [hνi]
      · rw [Finsupp.single_eq_of_ne ha, ← Finsupp.erase_ne ha (f := ν)]
        exact apply_eq_zero_of_weight_lt (he ▸ G.varDegree_pos a)
    refine Finsupp.mem_support_iff.1 hν ?_
    rw [hs, ← variableCoeffs_monomialSumMap, h, Finsupp.zero_apply]
  · rw [monomialSumMap_apply]
    exact sum_mem fun ν hν ↦ mul_mem (monomial_mem_stage
      (Finset.subset_biUnion_of_mem Finsupp.support hν)) (G.coeff_mem_stage _ _)

include G in
/-- The differential is linear over the coefficients. -/
theorem d_coefficient_mul (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d] (p : P)
    (x : A) : d (ι p * x) = ι p * d x := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | @homogeneous n x =>
    rw [IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) (G.coefficient_mem p) x.2,
      IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (G.coefficient_mem p)]
    simp

/-- A homogeneous element of degree `n` is the sum of the variables of degree `n` with their
coefficients and of an element of $P\langle X_{<n}\rangle$. -/
theorem exists_eq_sum_variableCoeffs_add {n : ℕ} {z : A} (hz : z ∈ 𝒜 n) :
    ∃ w ∈ 𝒜 n, (∃ V : Finset G.Variable, (∀ i ∈ V, G.varDegree i < n) ∧ w ∈ G.stage V) ∧
      z = ((G.variableCoeffs z).sum fun i p ↦ ι p * G.generator i) + w := by
  have hw : z - ((G.variableCoeffs z).sum fun i p ↦ ι p * G.generator i) ∈ 𝒜 n := by
    refine Submodule.sub_mem _ hz (Submodule.sum_mem _ fun i hi ↦ ?_)
    rw [← G.varDegree_eq_of_variableCoeffs_ne_zero hz (Finsupp.mem_support_iff.1 hi),
      ← zero_add (G.varDegree i)]
    exact SetLike.mul_mem_graded (G.coefficient_mem _) (G.generator_mem_grade i)
  refine ⟨_, hw, G.exists_stage_of_variableCoeffs_eq_zero hw ?_, (add_sub_cancel _ _).symm⟩
  rw [map_sub, Finsupp.sum, map_sum, sub_eq_zero]
  simp only [variableCoeffs_coefficient_mul, variableCoeffs_generator]
  ext a
  classical
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

end Stage

variable [IsLocalRing P] (G : GradedDividedPowerPolynomial 𝒜 γ ι) (d : A →ₗ[R] A)
  [IsDifferentialGradedAlgebra 𝒜 d]

variable [IsCompatibleWithDifferential γ d]

omit [IsCompatibleWithDifferential γ d] in
/-- If $\partial x_i$ is not a combination of the boundaries of other variables of the same degree
up to a boundary of the subalgebra on the variables of smaller degree, then the coefficient of $x_i$
in the boundary of every variable lies in the maximal ideal. -/
theorem variableCoeffs_d_generator_mem_maximalIdeal (i j : G.Variable)
    (H : ∀ (S : Finset G.Variable) (c : G.Variable → P) (y : A),
      (∀ a ∈ S, a ≠ i ∧ G.varDegree a = G.varDegree i) → y ∈ 𝒜 (G.varDegree i) →
      (∃ V : Finset G.Variable, (∀ a ∈ V, G.varDegree a < G.varDegree i) ∧ y ∈ G.stage V) →
      d (G.generator i) ≠ (∑ a ∈ S, ι (c a) * d (G.generator a)) + d y) :
    G.variableCoeffs (d (G.generator j)) i ∈ maximalIdeal P := by
  classical
  by_contra hi
  set z := d (G.generator j)
  set p := G.variableCoeffs z
  have hpi : p i ≠ 0 := fun h ↦ hi (h ▸ Ideal.zero_mem _)
  have hz : z ∈ 𝒜 (G.varDegree i) := IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (d := d)
    ((G.varDegree_add_one_eq_of_variableCoeffs_d_generator_ne_zero d hpi).symm ▸
      G.generator_mem_grade j)
  obtain ⟨w, hw, ⟨V, hV, hwV⟩, hzw⟩ := G.exists_eq_sum_variableCoeffs_add hz
  obtain ⟨u, hu⟩ : IsUnit (p i) := by simpa using hi
  have hdz : (∑ a ∈ p.support, ι (p a) * d (G.generator a)) + d w = 0 := by
    have : d z = 0 := IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜) (d := d) _
    rw [hzw, map_add, Finsupp.sum, map_sum] at this
    simpa only [G.d_coefficient_mul d] using this
  rw [← Finset.add_sum_erase _ _ (Finsupp.mem_support_iff.2 hpi), ← hu] at hdz
  have hdz' := congrArg (ι (↑u⁻¹ : P) * ·) hdz
  simp only [mul_add, Finset.mul_sum, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul,
    mul_zero] at hdz'
  refine H (p.support.erase i) (fun a ↦ -(↑u⁻¹ * p a)) (ι (-(↑u⁻¹ : P)) * w)
    (fun a ha ↦ ⟨Finset.ne_of_mem_erase ha, G.varDegree_eq_of_variableCoeffs_ne_zero hz
      (Finsupp.mem_support_iff.1 (Finset.mem_of_mem_erase ha))⟩) ?_
    ⟨V, hV, mul_mem (G.coeff_mem_stage V _) hwV⟩ ?_
  · simpa using SetLike.mul_mem_graded (G.coefficient_mem (-(↑u⁻¹ : P))) hw
  · rw [G.d_coefficient_mul d]
    simp only [map_neg, neg_mul, Finset.sum_neg_distrib]
    rw [← sub_eq_zero, ← hdz']
    abel

/-- If `P⟨X⟩` is a resolution of the residue field with minimal complex of Γ-indecomposables, the
boundary of a variable is not a combination of the boundaries of other variables of the same degree
up to a boundary of the subalgebra on the variables of smaller degree. -/
theorem d_generator_ne_sum_add
    (hexact : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → d a = 0 → ∃ b ∈ 𝒜 (m + 1), d b = a)
    (hJ : G.boundaryIdeal d = maximalIdeal P)
    (hmin : ∀ i j, G.variableCoeffs (d (G.generator j)) i ∈ maximalIdeal P)
    {j : G.Variable} {S : Finset G.Variable} (c : G.Variable → P) {y : A}
    (hS : ∀ i ∈ S, i ≠ j ∧ G.varDegree i = G.varDegree j) (hy : y ∈ 𝒜 (G.varDegree j))
    (hV : ∃ V : Finset G.Variable, (∀ i ∈ V, G.varDegree i < G.varDegree j) ∧ y ∈ G.stage V) :
    d (G.generator j) ≠ (∑ i ∈ S, ι (c i) * d (G.generator i)) + d y := by
  classical
  intro heq
  obtain ⟨V, hV, hyV⟩ := hV
  set z := G.generator j - ∑ i ∈ S, ι (c i) * G.generator i - y
  have hz : z ∈ 𝒜 (G.varDegree j) := by
    refine Submodule.sub_mem _ (Submodule.sub_mem _ (G.generator_mem_grade j)
      (Submodule.sum_mem _ fun i hi ↦ ?_)) hy
    simpa [(hS i hi).2] using
      SetLike.mul_mem_graded (G.coefficient_mem (c i)) (G.generator_mem_grade i)
  have hdz : d z = 0 := by
    rw [map_sub, map_sub, map_sum, heq]
    simp only [G.d_coefficient_mul d]
    abel
  obtain ⟨b, -, hb⟩ := hexact _ z (G.varDegree_pos j) hz hdz
  have h1 : G.variableCoeffs z j = 1 := by
    have hy0 := G.variableCoeffs_eq_zero_of_mem_stage hy hyV fun h ↦ (hV j h).false
    rw [map_sub, map_sub, map_sum]
    simp only [variableCoeffs_coefficient_mul, variableCoeffs_generator]
    simp only [Finsupp.sub_apply, Finsupp.finsetSum_apply, hy0, sub_zero]
    rw [Finset.sum_eq_zero fun i hi ↦ by simp [Finsupp.single_eq_of_ne (hS i hi).1.symm]]
    simp
  have hm := G.variableCoeffs_d_sub_sum_mem d b j
  rw [hJ, hb, h1] at hm
  have h1m := (Submodule.sub_mem_iff_left _ (Ideal.sum_mem _ fun i _ ↦
    Ideal.mul_mem_left _ _ (hmin j i))).1 hm
  exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal P).ne_top h1m

/-- **Lemma 6.3.2** [Avr98], for the residue field and coefficients in degree zero. For `P⟨X⟩` a
resolution of the residue field of `P`, the boundaries of the variables minimally generate, in each
degree, if and only if the complex of Γ-indecomposables is minimal.

Source statement: "A semi-free Γ-extension $A\hookrightarrow A\langle X\rangle$ is an acyclic
closure of $S$ if and only if $X=X_{\geqslant1}$, $H(A\langle X\rangle)=S$, and the complex of free
$S$–modules $\mathrm{Ind}^\gamma_AA\langle X\rangle$ of Construction 6.2.5 is minimal."

This is the case $S=k$, with $A$ the local ring `P` in degree zero. All variables have positive
degree, and $H(P\langle X\rangle)=k$ is assumed (`hexact`, `hJ`). The left side is the minimality in
conditions (2) and (3) of [Avr98, Construction 6.3.1]: no $\partial x_j$ is $\sum_ic_i\,\partial
x_i+\partial y$ with other variables $x_i$ of the degree of $x_j$ and `y` of that degree in the
variables of smaller degree. The right side is minimality of the Γ-indecomposables in the
coordinates `variableCoeffs`. -/
@[paper Avr98 "6.3.2" "for the residue field, coefficients in degree 0"]
theorem forall_d_generator_ne_iff_variableCoeffs_mem
    (hexact : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → d a = 0 → ∃ b ∈ 𝒜 (m + 1), d b = a)
    (hJ : G.boundaryIdeal d = maximalIdeal P) :
    (∀ (j : G.Variable) (S : Finset G.Variable) (c : G.Variable → P) (y : A),
        (∀ i ∈ S, i ≠ j ∧ G.varDegree i = G.varDegree j) → y ∈ 𝒜 (G.varDegree j) →
        (∃ V : Finset G.Variable, (∀ i ∈ V, G.varDegree i < G.varDegree j) ∧ y ∈ G.stage V) →
        d (G.generator j) ≠ (∑ i ∈ S, ι (c i) * d (G.generator i)) + d y) ↔
      ∀ i j, G.variableCoeffs (d (G.generator j)) i ∈ maximalIdeal P :=
  ⟨fun H i j ↦ G.variableCoeffs_d_generator_mem_maximalIdeal d i j (H i),
    fun hmin _ _ c _ hS hy hV ↦ G.d_generator_ne_sum_add d hexact hJ hmin c hS hy hV⟩

end DividedPowers.TateResolution.GradedDividedPowerPolynomial
