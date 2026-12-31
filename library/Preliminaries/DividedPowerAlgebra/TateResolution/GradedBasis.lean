/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/GradedBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomial

/-!
# The monomial basis of an algebra of divided power polynomials

Let $A$ be an algebra of divided power polynomials over $P$ in variables $T_j$ of positive
degrees. An exponent vector $\nu$ is admissible if $\nu_j \le 1$ for each $T_j$ of odd degree; its
monomial is the product of the $T_j^{(\nu_j)}$ in the order of the variables. The monomials of
degree $n$ are a basis of the degree $n$ part of $A$ over $P$.

## Main definitions

* `DividedPowers.TateResolution.GradedDividedPowerPolynomial.IsAdmissible`, `weight`: admissible
  exponent vectors and their degrees.
* `DividedPowers.TateResolution.GradedDividedPowerPolynomial.monomial`: the monomial of an
  exponent vector.
* `DividedPowers.TateResolution.GradedDividedPowerPolynomial.stage`, `stageGrade`: the stage of a
  finite set of variables and its homogeneous parts.
* `DividedPowers.TateResolution.GradedDividedPowerPolynomial.gradeEquiv`: the basis of the degree
  $n$ part.

## Main results

* `DividedPowers.TateResolution.GradedDividedPowerPolynomial.odd_decomposition`,
  `even_decomposition`: expansion along one variable.
* `DividedPowers.TateResolution.GradedDividedPowerPolynomial.free_grade`, `finite_grade`: the
  homogeneous parts are free, respectively finite, over $R$ if $P$ is.

## Implementation notes

The order of the variables changes a monomial by a sign only. Freeness and finiteness do not
depend on it and choose a well-order.

## References

* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
* [Stacks Project, Tag 09PQ](https://stacks.math.columbia.edu/tag/09PQ)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w

namespace GradedDividedPowerPolynomial

noncomputable section

variable {R : Type u} {P : Type v} {A : Type w}
  [CommRing R] [Ring P] [Algebra R P] [Ring A] [Algebra R A]
  {Aᵢ : ℕ → Submodule R A} [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
  {γ : DividedPowerStructure Aᵢ} {ι : P →ₐ[R] A}

/-- The variables of all degrees. It is an `abbrev` so that pairs can be used as variables. -/
abbrev Variable (G : GradedDividedPowerPolynomial Aᵢ γ ι) : Type w :=
  Σ n : ℕ, G.indices n

/-- The degree of a variable. -/
def varDegree (G : GradedDividedPowerPolynomial Aᵢ γ ι) (j : G.Variable) : ℕ :=
  j.1 + 1

/-- The degrees of the variables are positive. -/
theorem varDegree_pos (G : GradedDividedPowerPolynomial Aᵢ γ ι) (j : G.Variable) :
    0 < G.varDegree j :=
  Nat.succ_pos _

/-- A variable is homogeneous of its degree. -/
theorem generator_mem_grade (G : GradedDividedPowerPolynomial Aᵢ γ ι) (j : G.Variable) :
    G.generator j ∈ Aᵢ (G.varDegree j) :=
  G.generator_mem j

/-- A variable of even degree lies in the positive even part. -/
theorem generator_mem_positiveEvenPart (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    {j : G.Variable} (hj : Even (G.varDegree j)) :
    G.generator j ∈ positiveEvenPart Aᵢ :=
  mem_positiveEvenPart_of_even Aᵢ _ (G.varDegree_pos j) hj (G.generator_mem_grade j)

/-- An exponent vector is admissible if its exponents at the variables of odd degree are at most
one. -/
def IsAdmissible (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    (ν : G.Variable →₀ ℕ) : Prop :=
  ∀ j : G.Variable, Odd (G.varDegree j) → ν j ≤ 1

/-- The degree $\sum_j \nu_j \deg T_j$ of an exponent vector. -/
def weight (G : GradedDividedPowerPolynomial Aᵢ γ ι) (ν : G.Variable →₀ ℕ) : ℕ :=
  ν.sum fun j k ↦ k * G.varDegree j

/-- The zero vector has degree zero. -/
@[simp]
theorem weight_zero (G : GradedDividedPowerPolynomial Aᵢ γ ι) :
    G.weight 0 = 0 := by
  simp [weight]

/-- The zero vector is admissible. -/
theorem isAdmissible_zero (G : GradedDividedPowerPolynomial Aᵢ γ ι) :
    G.IsAdmissible 0 :=
  fun _ _ ↦ by simp

/-- An admissible vector remains admissible without one of its variables. -/
theorem IsAdmissible.erase {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    {ν : G.Variable →₀ ℕ} (hν : G.IsAdmissible ν)
    (j : G.Variable) : G.IsAdmissible (ν.erase j) := by
  intro i hi
  by_cases h : i = j
  · subst h; simp
  · rw [Finsupp.erase_ne h]; exact hν i hi

/-- The degree is the contribution of one variable plus that of the others. -/
theorem weight_erase {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    (ν : G.Variable →₀ ℕ) (j : G.Variable) :
    G.weight ν = ν j * G.varDegree j + G.weight (ν.erase j) := by
  simpa [weight] using
    (Finsupp.add_sum_erase' ν j (fun i k ↦ k * G.varDegree i) (fun _ ↦ by simp)).symm

/-- The contribution of one variable is at most the degree. -/
theorem le_weight {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    (ν : G.Variable →₀ ℕ) (j : G.Variable) :
    ν j * G.varDegree j ≤ G.weight ν := by
  rw [weight_erase ν j]
  lia

/-- A variable that occurs has at most the degree of the vector. -/
theorem varDegree_le_weight {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    {ν : G.Variable →₀ ℕ} {j : G.Variable} (hj : j ∈ ν.support) :
    G.varDegree j ≤ G.weight ν := by
  calc G.varDegree j = 1 * G.varDegree j := (one_mul _).symm
    _ ≤ ν j * G.varDegree j :=
      Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj))
    _ ≤ G.weight ν := le_weight ν j

/-- The admissible exponent vectors of degree $n$. -/
def monomialSet (G : GradedDividedPowerPolynomial Aᵢ γ ι) (n : ℕ) :
    Set (G.Variable →₀ ℕ) :=
  {ν : G.Variable →₀ ℕ | G.IsAdmissible ν ∧ G.weight ν = n}

/-- The type of admissible exponent vectors of degree $n$. -/
def Monomials (G : GradedDividedPowerPolynomial Aᵢ γ ι) (n : ℕ) : Type w :=
  ↥(G.monomialSet n)

/-- A monomial of degree $n$ as an exponent vector. -/
instance (G : GradedDividedPowerPolynomial Aᵢ γ ι) (n : ℕ) :
    CoeHead (G.Monomials n) (G.Variable →₀ ℕ) :=
  ⟨Subtype.val⟩

/-- Two monomials of degree $n$ are equal if their exponent vectors are. -/
@[ext]
theorem Monomials.ext {G : GradedDividedPowerPolynomial Aᵢ γ ι} {n : ℕ}
    {ν μ : G.Monomials n} (h : (ν : G.Variable →₀ ℕ) = (μ : G.Variable →₀ ℕ)) : ν = μ :=
  Subtype.ext h

/-- A variable of larger degree than the vector does not occur. -/
theorem apply_eq_zero_of_weight_lt {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    {ν : G.Variable →₀ ℕ} {j : G.Variable} (hj : G.weight ν < G.varDegree j) : ν j = 0 := by
  by_contra h
  exact absurd (varDegree_le_weight (Finsupp.mem_support_iff.2 h)) (by lia)

/-- If there are finitely many variables in each degree, there are finitely many monomials in each
degree. -/
theorem finite_monomials (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    [∀ i : ℕ, Finite (G.indices i)] (n : ℕ) : Finite (G.Monomials n) := by
  classical
  refine Finite.of_injective
    (β := (Σ i : Fin n, G.indices (i : ℕ)) → Fin (n + 1))
    (fun ν j ↦ ⟨(ν : G.Variable →₀ ℕ) ⟨(j.1 : ℕ), j.2⟩, ?_⟩) ?_
  · have hb := le_weight (ν : G.Variable →₀ ℕ) (⟨(j.1 : ℕ), j.2⟩ : G.Variable)
    rw [ν.2.2] at hb
    have h1 : (ν : G.Variable →₀ ℕ) ⟨(j.1 : ℕ), j.2⟩ * 1 ≤
        (ν : G.Variable →₀ ℕ) ⟨(j.1 : ℕ), j.2⟩ * G.varDegree ⟨(j.1 : ℕ), j.2⟩ :=
      Nat.mul_le_mul_left _ (G.varDegree_pos _)
    lia
  · intro ν μ h
    refine Monomials.ext (Finsupp.ext fun j ↦ ?_)
    by_cases hj : (j.1 : ℕ) < n
    · exact congrArg (fun x : Fin (n + 1) ↦ (x : ℕ))
        (congrFun h (⟨⟨j.1, hj⟩, j.2⟩ : Σ i : Fin n, G.indices (i : ℕ)))
    · have hd : n < G.varDegree j := by simp only [varDegree]; lia
      rw [apply_eq_zero_of_weight_lt (ν := (ν : G.Variable →₀ ℕ)) (by rw [ν.2.2]; exact hd),
        apply_eq_zero_of_weight_lt (ν := (μ : G.Variable →₀ ℕ)) (by rw [μ.2.2]; exact hd)]

/-- The divided power $T_j^{(k)}$ of a variable; for a variable of odd degree it is the power
$T_j^k$. -/
def variablePower (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    (j : G.Variable) (k : ℕ) : A :=
  if Odd (G.varDegree j) then G.generator j ^ k else γ.dpow k (G.generator j)

/-- $T_j^{(0)} = 1$. -/
@[simp]
theorem variablePower_zero (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    (j : G.Variable) : G.variablePower j 0 = 1 := by
  rw [variablePower]
  split_ifs with h
  · exact pow_zero _
  · exact γ.dpow_zero (G.generator_mem_positiveEvenPart (Nat.not_odd_iff_even.1 h))

/-- $T_j^{(1)} = T_j$. -/
@[simp]
theorem variablePower_one (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    (j : G.Variable) : G.variablePower j 1 = G.generator j := by
  rw [variablePower]
  split_ifs with h
  · exact pow_one _
  · exact γ.dpow_one (G.generator_mem_positiveEvenPart (Nat.not_odd_iff_even.1 h))

/-- $T_j^{(k)}$ is homogeneous of degree $k \deg T_j$; for odd degree $k \le 1$ is required. -/
theorem variablePower_mem_grade (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    (j : G.Variable) (k : ℕ) (hk : Odd (G.varDegree j) → k ≤ 1) :
    G.variablePower j k ∈ Aᵢ (k * G.varDegree j) := by
  rw [variablePower]
  split_ifs with h
  · have hk1 : k ≤ 1 := hk h
    interval_cases k
    · simpa using SetLike.one_mem_graded Aᵢ
    · simpa using G.generator_mem_grade j
  · have h' := Nat.not_odd_iff_even.1 h
    exact dpow_mem_grade_of_even Aᵢ _ (G.varDegree_pos j) h' γ _ (G.generator_mem_grade j) k

/-- The monomial of an exponent vector: the product of the $T_j^{(\nu_j)}$ in the order of the
variables. -/
def monomial (G : GradedDividedPowerPolynomial Aᵢ γ ι) [LinearOrder G.Variable]
    (ν : G.Variable →₀ ℕ) : A :=
  ((ν.support.sort).map fun j ↦ G.variablePower j (ν j)).prod

/-- The monomial of the zero vector is one. -/
@[simp]
theorem monomial_zero (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    [LinearOrder G.Variable] : G.monomial 0 = 1 := by
  simp [monomial]

/-- A monomial is the power of its smallest variable times the monomial of the others. -/
theorem monomial_erase {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    [LinearOrder G.Variable] (ν : G.Variable →₀ ℕ) (j : G.Variable)
    (hlt : ∀ x ∈ ν.support, x ≠ j → j < x) :
    G.monomial ν = G.variablePower j (ν j) * G.monomial (ν.erase j) := by
  classical
  by_cases hj : j ∈ ν.support
  · have hne : j ∉ ν.support.erase j := Finset.notMem_erase _ _
    have hle : ∀ b ∈ ν.support.erase j, j ≤ b := fun b hb ↦
      le_of_lt (hlt b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb))
    have hsort : (ν.support).sort = j :: ((ν.erase j).support).sort := by
      rw [Finsupp.support_erase, ← Finset.sort_insert _ hle hne, Finset.insert_erase hj]
    rw [monomial, monomial, hsort, List.map_cons, List.prod_cons]
    congr 1
    refine congrArg List.prod (List.map_congr_left fun i hi ↦ ?_)
    have hi' : i ∈ (ν.erase j).support := (Finset.mem_sort _).1 hi
    rw [Finsupp.support_erase] at hi'
    rw [Finsupp.erase_ne (Finset.ne_of_mem_erase hi')]
  · rw [Finsupp.notMem_support_iff.1 hj, Finsupp.erase_of_notMem_support hj,
      variablePower_zero, one_mul]

/-- The monomial of an admissible vector is homogeneous of the degree of the vector. -/
theorem monomial_mem_grade {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    [LinearOrder G.Variable] {ν : G.Variable →₀ ℕ} (hν : G.IsAdmissible ν) :
    G.monomial ν ∈ Aᵢ (G.weight ν) := by
  classical
  suffices h : ∀ (c : ℕ) (μ : G.Variable →₀ ℕ), μ.support.card ≤ c → G.IsAdmissible μ →
      G.monomial μ ∈ Aᵢ (G.weight μ) from h ν.support.card ν le_rfl hν
  intro c
  induction c with
  | zero =>
    intro μ hc _
    rw [Finsupp.support_eq_empty.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 hc))]
    simpa using SetLike.one_mem_graded Aᵢ
  | succ c ih =>
    intro μ hc hμ
    rcases μ.support.eq_empty_or_nonempty with he | hne
    · rw [Finsupp.support_eq_empty.1 he]
      simpa using SetLike.one_mem_graded Aᵢ
    · set j := μ.support.min' hne with hjdef
      have hjmem : j ∈ μ.support := Finset.min'_mem _ hne
      have hlt : ∀ x ∈ μ.support, x ≠ j → j < x := fun x hx hxj ↦
        lt_of_le_of_ne (Finset.min'_le _ _ hx) (Ne.symm hxj)
      have hcard : (μ.erase j).support.card ≤ c := by
        rw [Finsupp.support_erase]
        have := Finset.card_erase_of_mem hjmem
        lia
      rw [monomial_erase μ j hlt, weight_erase μ j]
      exact SetLike.GradedMul.mul_mem
        (G.variablePower_mem_grade j (μ j) (hμ j))
        (ih _ hcard (hμ.erase j))

/-! ### Finite stages -/

/-- The stage of a finite set $S$ of variables: the subring generated by the coefficients and the
divided powers of the $T_j$, $j \in S$. It is an `abbrev` so that the lemmas on finite stages
apply. -/
abbrev stage (G : GradedDividedPowerPolynomial Aᵢ γ ι) (S : Finset G.Variable) :
    Subring A :=
  finiteVariableStage γ ι G.generator S

/-- The coefficients lie in every stage. -/
theorem coeff_mem_stage (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    (S : Finset G.Variable) (p : P) : ι p ∈ G.stage S :=
  Subring.subset_closure (Or.inl ⟨p, rfl⟩)

/-- A stage is closed under scalar multiplication. -/
theorem smul_mem_stage (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    (S : Finset G.Variable) (r : R) {x : A} (hx : x ∈ G.stage S) : r • x ∈ G.stage S := by
  rw [Algebra.smul_def, ← ι.commutes r]
  exact mul_mem (G.coeff_mem_stage S _) hx

/-- The divided powers of a variable of $S$ lie in the stage of $S$. -/
theorem variablePower_mem_stage (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    {S : Finset G.Variable} {j : G.Variable} (hj : j ∈ S) (k : ℕ) :
    G.variablePower j k ∈ G.stage S := by
  rw [variablePower]
  split_ifs
  · have hg : G.generator j ∈ G.stage S :=
      Subring.subset_closure (Or.inr ⟨j, hj, Or.inl rfl⟩)
    exact pow_mem hg k
  · exact Subring.subset_closure (Or.inr ⟨j, hj, Or.inr ⟨k, rfl⟩⟩)

/-- The stage of a smaller set is contained in the stage of a larger one. -/
theorem stage_mono (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    {S T : Finset G.Variable} (h : S ⊆ T) : G.stage S ≤ G.stage T :=
  Subring.closure_le.2 fun x hx ↦ by
    rcases hx with hx | ⟨j, hjS, hj⟩
    · exact Subring.subset_closure (Or.inl hx)
    · exact Subring.subset_closure (Or.inr ⟨j, h hjS, hj⟩)

/-- The stage of the empty set consists of the coefficients. -/
theorem mem_stage_empty_iff (G : GradedDividedPowerPolynomial Aᵢ γ ι) {x : A} :
    x ∈ G.stage (∅ : Finset G.Variable) ↔ ∃ p : P, ι p = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨p, hp⟩ ↦ hp ▸ G.coeff_mem_stage _ p⟩
  have hle : G.stage (∅ : Finset G.Variable) ≤ ι.range.toSubring := by
    refine Subring.closure_le.2 fun y hy ↦ ?_
    rcases hy with hy | ⟨j, hj, -⟩
    · exact Subalgebra.mem_toSubring.2 ((AlgHom.mem_range ι).2 hy)
    · simp at hj
  exact (AlgHom.mem_range ι).1 (Subalgebra.mem_toSubring.1 (hle hx))

/-- A monomial in the variables of $S$ lies in the stage of $S$. -/
theorem monomial_mem_stage {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    [LinearOrder G.Variable] {ν : G.Variable →₀ ℕ} {S : Finset G.Variable}
    (h : ν.support ⊆ S) : G.monomial ν ∈ G.stage S := by
  refine list_prod_mem fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact G.variablePower_mem_stage (h ((Finset.mem_sort _).1 hi)) _

/-- The part of degree $n$ of a stage. -/
def stageGrade (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    (S : Finset G.Variable) (n : ℕ) : Submodule R A where
  carrier := {x : A | x ∈ Aᵢ n ∧ x ∈ G.stage S}
  zero_mem' := ⟨Submodule.zero_mem _, Subring.zero_mem _⟩
  add_mem' hx hy := ⟨Submodule.add_mem _ hx.1 hy.1, Subring.add_mem _ hx.2 hy.2⟩
  smul_mem' r _ hx := ⟨Submodule.smul_mem _ r hx.1, G.smul_mem_stage S r hx.2⟩

/-- An element lies in the degree $n$ part of a stage if it lies in the stage and has degree $n$. -/
@[simp]
theorem mem_stageGrade {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    {S : Finset G.Variable} {n : ℕ} {x : A} :
    x ∈ G.stageGrade S n ↔ x ∈ Aᵢ n ∧ x ∈ G.stage S := Iff.rfl

/-! ### Combinations of monomials -/

/-- The linear map $(c_\nu) \mapsto \sum_\nu T^{(\nu)} c_\nu$. -/
def monomialSumMap (G : GradedDividedPowerPolynomial Aᵢ γ ι) [LinearOrder G.Variable] :
    ((G.Variable →₀ ℕ) →₀ P) →ₗ[R] A :=
  Finsupp.lsum R fun ν ↦ (LinearMap.mulLeft R (G.monomial ν)).comp ι.toLinearMap

/-- The value of the linear map as a sum. -/
theorem monomialSumMap_apply (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    [LinearOrder G.Variable] (c : (G.Variable →₀ ℕ) →₀ P) :
    G.monomialSumMap c = c.sum fun ν p ↦ G.monomial ν * ι p :=
  Finsupp.lsum_apply R _ c

/-- The value at a family with one coefficient. -/
@[simp]
theorem monomialSumMap_single (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    [LinearOrder G.Variable] (ν : G.Variable →₀ ℕ) (p : P) :
    G.monomialSumMap (Finsupp.single ν p) = G.monomial ν * ι p := by
  rw [monomialSumMap_apply, Finsupp.sum_single_index (by simp)]

/-- An admissible exponent vector of degree $n$ in the variables of $S$. -/
def IsStageExponent (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    (S : Finset G.Variable) (n : ℕ) (ν : G.Variable →₀ ℕ) : Prop :=
  G.IsAdmissible ν ∧ G.weight ν = n ∧ ν.support ⊆ S

/-- The condition holds for a larger set of variables. -/
theorem IsStageExponent.mono {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    {S T : Finset G.Variable} {n : ℕ} {ν : G.Variable →₀ ℕ}
    (h : G.IsStageExponent S n ν) (hST : S ⊆ T) : G.IsStageExponent T n ν :=
  ⟨h.1, h.2.1, h.2.2.trans hST⟩

/-- The $P$-combinations of the monomials of degree $n$ in the variables of $S$. -/
def repSubmodule (G : GradedDividedPowerPolynomial Aᵢ γ ι) [LinearOrder G.Variable]
    (S : Finset G.Variable) (n : ℕ) : Submodule R A :=
  Submodule.map G.monomialSumMap (Finsupp.supported P R {ν | G.IsStageExponent S n ν})

/-- An element is such a combination if it is the value at a family supported on these monomials. -/
theorem mem_repSubmodule_iff {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    [LinearOrder G.Variable] {S : Finset G.Variable} {n : ℕ} {x : A} :
    x ∈ G.repSubmodule S n ↔ ∃ c : (G.Variable →₀ ℕ) →₀ P,
      (∀ ν ∈ c.support, G.IsStageExponent S n ν) ∧ G.monomialSumMap c = x := by
  refine ⟨fun ⟨c, hc, hx⟩ ↦ ⟨c, fun ν hν ↦ (Finsupp.mem_supported R c).1 hc hν, hx⟩,
    fun ⟨c, hc, hx⟩ ↦ ⟨c, (Finsupp.mem_supported R c).2 fun ν hν ↦ hc ν hν, hx⟩⟩

/-- A multiple of one monomial is such a combination. -/
theorem monomial_mul_mem_repSubmodule {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    [LinearOrder G.Variable] {S : Finset G.Variable} {n : ℕ} {ν : G.Variable →₀ ℕ}
    (hν : G.IsStageExponent S n ν) (p : P) :
    G.monomial ν * ι p ∈ G.repSubmodule S n :=
  mem_repSubmodule_iff.2 ⟨Finsupp.single ν p, fun μ hμ ↦ by
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hμ)]; exact hν, by simp⟩

private theorem monomial_mul_coeff_mem_grade {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    [LinearOrder G.Variable] {ν : G.Variable →₀ ℕ} {n : ℕ} (hν : G.IsAdmissible ν)
    (hw : G.weight ν = n) (p : P) : G.monomial ν * ι p ∈ Aᵢ n := by
  have h0 : G.monomial ν * ι p ∈ Aᵢ (G.weight ν + 0) :=
    SetLike.GradedMul.mul_mem (monomial_mem_grade hν) (G.coefficient_mem _)
  rwa [hw, Nat.add_zero] at h0

/-- The combinations have degree $n$ and lie in the stage. -/
theorem repSubmodule_le_stageGrade {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    [LinearOrder G.Variable] (S : Finset G.Variable) (n : ℕ) :
    G.repSubmodule S n ≤ G.stageGrade S n := by
  rintro x ⟨c, hc, rfl⟩
  rw [monomialSumMap_apply]
  refine Submodule.sum_mem _ fun ν hν ↦ ?_
  have h := (Finsupp.mem_supported R c).1 hc hν
  exact ⟨monomial_mul_coeff_mem_grade h.1 h.2.1 _,
    mul_mem (monomial_mem_stage h.2.2) (G.coeff_mem_stage S _)⟩

/-- The combinations for a smaller set of variables are combinations for a larger one. -/
theorem repSubmodule_mono {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    [LinearOrder G.Variable] {S T : Finset G.Variable} (hST : S ⊆ T) (n : ℕ) :
    G.repSubmodule S n ≤ G.repSubmodule T n := by
  rintro x ⟨c, hc, rfl⟩
  exact mem_repSubmodule_iff.2
    ⟨c, fun ν hν ↦ ((Finsupp.mem_supported R c).1 hc hν).mono hST, rfl⟩

/-- $T_j^{(k)} = T_j^k$ if $T_j$ has odd degree. -/
theorem variablePower_of_odd (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    {j : G.Variable} (hj : Odd (G.varDegree j)) (k : ℕ) :
    G.variablePower j k = G.generator j ^ k := by
  rw [variablePower]
  split_ifs
  · rfl

/-- $T_j^{(k)}$ is the divided power of $T_j$ if $T_j$ has even degree. -/
theorem variablePower_of_even (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    {j : G.Variable} (hj : Even (G.varDegree j)) (k : ℕ) :
    G.variablePower j k = γ.dpow k (G.generator j) := by
  rw [variablePower]
  split_ifs with h
  · exact absurd hj (Nat.not_even_iff_odd.2 h)
  · rfl

/-! ### Adjoining one variable -/

section OneVariable

variable {S T : Subring A} [Algebra R S] {Sᵢ : ℕ → Submodule R S} [GradedAlgebra Sᵢ] {d : ℕ}

omit [Algebra R A] in
private theorem coe_oddEquiv {e : OddVariableExtension Sᵢ d ≃+* T} {t : A}
    (he : ∀ b, (e (OddVariableExtension.inclusion Sᵢ d b) : A) = b)
    (ht : (e (OddVariableExtension.generator Sᵢ d) : A) = t) (x : OddVariableExtension Sᵢ d) :
    (e x : A) = ((OddVariableExtension.coefficients Sᵢ d x).1 : A) +
      ((OddVariableExtension.coefficients Sᵢ d x).2 : A) * t := by
  conv_lhs => rw [← OddVariableExtension.inclusion_fst_add_inclusion_snd_mul_generator Sᵢ d x]
  rw [map_add, map_mul, Subring.coe_add, Subring.coe_mul, he, ht]
  exact congrArg (fun b ↦ (x.fst : A) + b * t) (he x.snd)

omit [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ] in
private theorem exists_eq_add_mul_of_oddEquiv {e : OddVariableExtension Sᵢ d ≃+* T} {t : A}
    (he : ∀ b, (e (OddVariableExtension.inclusion Sᵢ d b) : A) = b)
    (ht : (e (OddVariableExtension.generator Sᵢ d) : A) = t)
    (hgr : ∀ m x, x ∈ OddVariableExtension.grade Sᵢ d m ↔ (e x : A) ∈ Aᵢ m)
    {n : ℕ} {x : A} (hx : x ∈ Aᵢ n) (hxT : x ∈ T) :
    ∃ b₀ b₁ : A, (b₀ ∈ Aᵢ n ∧ b₀ ∈ S) ∧ (b₁ ∈ Aᵢ (n - d) ∧ b₁ ∈ S) ∧ (d ≤ n ∨ b₁ = 0) ∧
      x = b₀ + b₁ * t := by
  have hS (m : ℕ) {b : S} (hb : b ∈ Sᵢ m) : (b : A) ∈ Aᵢ m :=
    he b ▸ (hgr m _).1 (OddVariableExtension.inclusion_mem_grade Sᵢ d m hb)
  obtain ⟨y, hy⟩ := e.surjective ⟨x, hxT⟩
  have hyx : (e y : A) = x := congrArg Subtype.val hy
  obtain ⟨h₀, h₁⟩ := (OddVariableExtension.mem_grade_coefficients_iff Sᵢ d n y).1
    ((hgr n y).2 (hyx.symm ▸ hx))
  refine ⟨_, _, ⟨hS n h₀, Subtype.property _⟩, ⟨?_, Subtype.property _⟩, ?_,
    hyx.symm.trans (coe_oddEquiv he ht y)⟩ <;> split_ifs at h₁ with hd
  · exact hS _ h₁
  · rw [(Submodule.mem_bot R).1 h₁]
    exact Submodule.zero_mem _
  · exact Or.inl hd
  · exact Or.inr (congrArg Subtype.val ((Submodule.mem_bot R).1 h₁))

omit [Algebra R A] in
private theorem eq_zero_of_oddEquiv {e : OddVariableExtension Sᵢ d ≃+* T} {t : A}
    (he : ∀ b, (e (OddVariableExtension.inclusion Sᵢ d b) : A) = b)
    (ht : (e (OddVariableExtension.generator Sᵢ d) : A) = t) {b₀ b₁ : A} (h₀ : b₀ ∈ S)
    (h₁ : b₁ ∈ S) (h : b₀ + b₁ * t = 0) : b₀ = 0 ∧ b₁ = 0 := by
  have hy : e ((OddVariableExtension.coefficients Sᵢ d).symm (⟨b₀, h₀⟩, ⟨b₁, h₁⟩)) = 0 := by
    apply Subtype.ext
    rw [coe_oddEquiv he ht, LinearEquiv.apply_symm_apply]
    exact h
  have h' := (LinearEquiv.map_eq_zero_iff _).1 ((map_eq_zero_iff e e.injective).1 hy)
  exact ⟨congrArg (fun p ↦ (p.1 : A)) h', congrArg (fun p ↦ (p.2 : A)) h'⟩

private theorem coe_evenEquiv {e : EvenVariableAlgebra S ≃+* T} {t : ℕ → A}
    (he : ∀ b, (e (EvenVariableAlgebra.coeffEmbedding b) : A) = b)
    (ht : ∀ k, (e (EvenVariableAlgebra.monomial k 1) : A) = t k) (x : EvenVariableAlgebra S) :
    (e x : A) = ∑ k ∈ x.coeff.support, t k * (x.coeff k : A) := by
  conv_lhs => rw [← EvenVariableAlgebra.sum_monomial x]
  rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← ht, ← he, ← Subring.coe_mul, ← map_mul, EvenVariableAlgebra.coeffEmbedding_apply,
    EvenVariableAlgebra.monomial_mul_monomial]
  simp

omit [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ] [GradedAlgebra Sᵢ] in
private theorem exists_eq_sum_of_evenEquiv {e : EvenVariableAlgebra S ≃+* T} {t : ℕ → A}
    (he : ∀ b, (e (EvenVariableAlgebra.coeffEmbedding b) : A) = b)
    (ht : ∀ k, (e (EvenVariableAlgebra.monomial k 1) : A) = t k)
    (hgr : ∀ m x, x ∈ EvenVariableAlgebra.grade Sᵢ d m ↔ (e x : A) ∈ Aᵢ m)
    {n : ℕ} {x : A} (hx : x ∈ Aᵢ n) (hxT : x ∈ T) :
    ∃ (K : Finset ℕ) (b : ℕ → A), (∀ k ∈ K, k * d ≤ n) ∧
      (∀ k ∈ K, b k ∈ Aᵢ (n - k * d) ∧ b k ∈ S) ∧ x = ∑ k ∈ K, t k * b k := by
  obtain ⟨y, hy⟩ := e.surjective ⟨x, hxT⟩
  have hyx : (e y : A) = x := congrArg Subtype.val hy
  have hc := (EvenVariableAlgebra.mem_grade_iff Sᵢ d n y).1 ((hgr n y).2 (hyx.symm ▸ hx))
  have hle (k) (hk : k ∈ y.coeff.support) : k * d ≤ n := by
    by_contra h
    exact Finsupp.mem_support_iff.1 hk ((Submodule.mem_bot R).1 (by simpa [h] using hc k))
  refine ⟨y.coeff.support, fun k ↦ y.coeff k, hle, fun k hk ↦ ⟨?_, Subtype.property _⟩,
    hyx.symm.trans (coe_evenEquiv he ht y)⟩
  change (y.coeff k : A) ∈ Aᵢ (n - k * d)
  rw [← he (y.coeff k), ← hgr, EvenVariableAlgebra.coeffEmbedding_mem_grade_iff]
  simpa [hle k hk] using hc k

private theorem coe_monomial_of_evenEquiv [IsStrictlyGradedComm Sᵢ] {δ : DividedPowerStructure Sᵢ}
    [Fact (Even d)] {hd : 0 < d} {e : EvenVariableAlgebra S ≃+* T} {t : A}
    (ht : (e (EvenVariableAlgebra.monomial 1 1) : A) = t)
    (hdp : ∀ (n : ℕ) (x : EvenVariableAlgebra S),
      x ∈ positiveEvenPart (EvenVariableAlgebra.grade Sᵢ d) →
        γ.dpow n (e x : A) = (e ((evenVariableDividedPowerStructure d hd δ).dpow n x) : A))
    (k : ℕ) : (e (EvenVariableAlgebra.monomial k 1) : A) = γ.dpow k t := by
  rw [← ht, hdp k _ (mem_positiveEvenPart_of_even _ _ hd Fact.out
    (by simpa using EvenVariableAlgebra.monomial_one_mem_grade Sᵢ d 1)),
    evenVariableDividedPowerStructure_dpow_monomial_one]

private theorem eq_zero_of_evenEquiv {e : EvenVariableAlgebra S ≃+* T} {t : ℕ → A}
    (he : ∀ b, (e (EvenVariableAlgebra.coeffEmbedding b) : A) = b)
    (ht : ∀ k, (e (EvenVariableAlgebra.monomial k 1) : A) = t k) (K : Finset ℕ) (b : ℕ → A)
    (hb : ∀ k, b k ∈ S) (h : ∑ k ∈ K, t k * b k = 0) : ∀ k ∈ K, b k = 0 := by
  let y : EvenVariableAlgebra S := ⟨Finsupp.indicator K fun k _ ↦ ⟨b k, hb k⟩⟩
  have hy (k) (hk : k ∈ K) : y.coeff k = ⟨b k, hb k⟩ := Finsupp.indicator_of_mem hk _
  have hey : e y = 0 := by
    apply Subtype.ext
    rw [coe_evenEquiv he ht, Finset.sum_subset (Finsupp.support_indicator_subset K _)
      fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.1 hk, Subring.coe_zero, mul_zero]]
    exact (Finset.sum_congr rfl fun k hk ↦ by rw [hy k hk]).trans h
  intro k hk
  have hc := hy k hk
  rw [(map_eq_zero_iff e e.injective).1 hey] at hc
  exact (congrArg Subtype.val hc).symm

end OneVariable

/-- Let $j \notin S$ be a variable of odd degree and $T = S \cup \{j\}$. A homogeneous element of
the stage of $T$ is a sum $b_0 + b_1 T_j$ with $b_0, b_1$ homogeneous in the stage of $S$, in a
unique way. -/
theorem odd_decomposition {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    {S : Finset G.Variable} {j : G.Variable} (hj : j ∉ S) (hodd : Odd (G.varDegree j))
    {T : Finset G.Variable} (hT : ∀ a : G.Variable, a ∈ T ↔ a = j ∨ a ∈ S) :
    (∀ (n : ℕ) (x : A), x ∈ G.stageGrade T n → ∃ b₀ b₁ : A,
        b₀ ∈ G.stageGrade S n ∧ b₁ ∈ G.stageGrade S (n - G.varDegree j) ∧
        (G.varDegree j ≤ n ∨ b₁ = 0) ∧ x = b₀ + b₁ * G.generator j) ∧
      (∀ b₀ b₁ : A, b₀ ∈ G.stage S → b₁ ∈ G.stage S →
        b₀ + b₁ * G.generator j = 0 → b₀ = 0 ∧ b₁ = 0) := by
  let := Classical.decEq G.Variable
  obtain rfl : T = insert j S := by
    ext a
    rw [hT a, Finset.mem_insert]
  obtain ⟨_, -, Sᵢ, _, _, _, -, h, -⟩ := G.successor S j hj
  obtain ⟨e, he, ht, hgr, -⟩ := h hodd
  exact ⟨fun n x hx ↦ exists_eq_add_mul_of_oddEquiv he ht hgr hx.1 hx.2,
    fun b₀ b₁ h₀ h₁ ↦ eq_zero_of_oddEquiv he ht h₀ h₁⟩

/-- Let $j \notin S$ be a variable of even degree and $T = S \cup \{j\}$. A homogeneous element of
the stage of $T$ is a sum $\sum_k T_j^{(k)} b_k$ with $b_k$ homogeneous in the stage of $S$, in a
unique way. -/
theorem even_decomposition {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    {S : Finset G.Variable} {j : G.Variable} (hj : j ∉ S) (heven : Even (G.varDegree j))
    {T : Finset G.Variable} (hT : ∀ a : G.Variable, a ∈ T ↔ a = j ∨ a ∈ S) :
    (∀ (n : ℕ) (x : A), x ∈ G.stageGrade T n → ∃ (K : Finset ℕ) (b : ℕ → A),
        (∀ k ∈ K, k * G.varDegree j ≤ n) ∧
        (∀ k ∈ K, b k ∈ G.stageGrade S (n - k * G.varDegree j)) ∧
        x = ∑ k ∈ K, G.variablePower j k * b k) ∧
      (∀ (K : Finset ℕ) (b : ℕ → A), (∀ k, b k ∈ G.stage S) →
        ∑ k ∈ K, G.variablePower j k * b k = 0 → ∀ k ∈ K, b k = 0) := by
  let := Classical.decEq G.Variable
  obtain rfl : T = insert j S := by
    ext a
    rw [hT a, Finset.mem_insert]
  obtain ⟨_, -, Sᵢ, _, _, δ, -, -, h⟩ := G.successor S j hj
  have : Fact (Even (j.1 + 1)) := ⟨heven⟩
  obtain ⟨e, he, ht, hgr, hdp⟩ := h heven
  have ht' (k : ℕ) : (e (EvenVariableAlgebra.monomial k 1) : A) = G.variablePower j k :=
    (coe_monomial_of_evenEquiv ht hdp k).trans (G.variablePower_of_even heven k).symm
  exact ⟨fun n x hx ↦ exists_eq_sum_of_evenEquiv he ht' hgr hx.1 hx.2, eq_zero_of_evenEquiv he ht'⟩

private theorem exists_eq_sum_variablePower_mul {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    {S T : Finset G.Variable} {j : G.Variable} (hj : j ∉ S)
    (hT : ∀ a : G.Variable, a ∈ T ↔ a = j ∨ a ∈ S) {n : ℕ} {x : A} (hx : x ∈ G.stageGrade T n) :
    ∃ (K : Finset ℕ) (b : ℕ → A), (∀ k ∈ K, k * G.varDegree j ≤ n) ∧
      (∀ k ∈ K, Odd (G.varDegree j) → k ≤ 1) ∧
      (∀ k ∈ K, b k ∈ G.stageGrade S (n - k * G.varDegree j)) ∧
      x = ∑ k ∈ K, G.variablePower j k * b k := by
  rcases Nat.even_or_odd (G.varDegree j) with heven | hodd
  · obtain ⟨K, b, hK, hb, h⟩ := (even_decomposition hj heven hT).1 n x hx
    exact ⟨K, b, hK, fun _ _ ho ↦ absurd heven (Nat.not_even_iff_odd.2 ho), hb, h⟩
  · obtain ⟨b₀, b₁, h₀, h₁, hd, rfl⟩ := (odd_decomposition hj hodd hT).1 n x hx
    rcases hd with hd | rfl
    · refine ⟨{0, 1}, fun k ↦ if k = 0 then b₀ else
        ((-1 : R) ^ ((n - G.varDegree j) * G.varDegree j)) • b₁, ?_, ?_, ?_, ?_⟩
      · simpa using hd
      · simp
      · simpa using ⟨h₀, Submodule.smul_mem _ _ h₁⟩
      · rw [IsStrictlyGradedComm.graded_comm h₁.1 (G.generator_mem_grade j),
          Finset.sum_pair zero_ne_one]
        simp
    · exact ⟨{0}, fun _ ↦ b₀, by simp, by simp, by simpa using h₀, by simp⟩

private theorem eq_zero_of_sum_variablePower_mul_eq_zero
    {G : GradedDividedPowerPolynomial Aᵢ γ ι} {S T : Finset G.Variable} {j : G.Variable}
    (hj : j ∉ S) (hT : ∀ a : G.Variable, a ∈ T ↔ a = j ∨ a ∈ S) {n : ℕ} {K : Finset ℕ} {b : ℕ → A}
    (hK : ∀ k ∈ K, Odd (G.varDegree j) → k ≤ 1)
    (hb : ∀ k, b k ∈ G.stageGrade S (n - k * G.varDegree j)) (hb' : ∀ k ∉ K, b k = 0)
    (h : ∑ k ∈ K, G.variablePower j k * b k = 0) (k : ℕ) : b k = 0 := by
  by_cases hk : k ∈ K
  swap
  · exact hb' k hk
  rcases Nat.even_or_odd (G.varDegree j) with heven | hodd
  · exact (even_decomposition hj heven hT).2 K b (fun k ↦ (hb k).2) h k hk
  · have hK' : K ⊆ {0, 1} := fun k hk ↦ by
      simpa [Nat.le_one_iff_eq_zero_or_eq_one] using hK k hk hodd
    rw [Finset.sum_subset hK' fun k _ hk ↦ by rw [hb' k hk, mul_zero],
      Finset.sum_pair zero_ne_one, G.variablePower_zero, G.variablePower_one, one_mul,
      IsStrictlyGradedComm.graded_comm (R := R) (G.generator_mem_grade j) (hb 1).1,
      ← smul_mul_assoc] at h
    obtain ⟨h₀, h₁⟩ := (odd_decomposition hj hodd hT).2 _ _ (hb 0).2
      (G.smul_mem_stage S _ (hb 1).2) h
    rcases Finset.mem_insert.1 (hK' hk) with rfl | hk
    · exact h₀
    · rw [Finset.mem_singleton.1 hk]
      exact (isUnit_one.neg.pow _).smul_eq_zero.1 h₁

/-! ### Generation by the monomials -/

/-- Adding and removing a new variable gives the same vector. -/
theorem erase_add_single {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    {ν : G.Variable →₀ ℕ} {j : G.Variable} (hj : ν j = 0) (k : ℕ) :
    (ν + Finsupp.single j k).erase j = ν := by
  refine Finsupp.ext fun i ↦ ?_
  by_cases h : i = j
  · subst h; simp [hj]
  · rw [Finsupp.erase_ne h]
    simp [Finsupp.single_eq_of_ne h]

/-- The degree of a vector with a new variable. -/
theorem weight_add_single {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    {ν : G.Variable →₀ ℕ} {j : G.Variable} (hj : ν j = 0) (k : ℕ) :
    G.weight (ν + Finsupp.single j k) = G.weight ν + k * G.varDegree j := by
  rw [weight_erase (ν + Finsupp.single j k) j, erase_add_single hj k]
  simp [hj, Nat.add_comm]

/-- An admissible vector remains admissible with a new variable of admissible exponent. -/
theorem IsAdmissible.add_single {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    {ν : G.Variable →₀ ℕ} (hν : G.IsAdmissible ν) {j : G.Variable} (hj : ν j = 0) {k : ℕ}
    (hk : Odd (G.varDegree j) → k ≤ 1) : G.IsAdmissible (ν + Finsupp.single j k) := by
  intro i hi
  by_cases h : i = j
  · subst h; simpa [hj] using hk hi
  · simpa [Finsupp.single_eq_of_ne h] using hν i hi

/-- The product of a power of a smaller variable and a monomial is a monomial. -/
theorem variablePower_mul_monomial {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    [LinearOrder G.Variable] {j : G.Variable} {ν : G.Variable →₀ ℕ}
    (hν : ∀ x ∈ ν.support, j < x) (k : ℕ) :
    G.variablePower j k * G.monomial ν = G.monomial (ν + Finsupp.single j k) := by
  have hj : ν j = 0 := Finsupp.notMem_support_iff.1 fun h ↦ absurd (hν j h) (lt_irrefl j)
  have hlt : ∀ x ∈ (ν + Finsupp.single j k).support, x ≠ j → j < x := by
    intro x hx hxj
    rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
    · exact hν x h
    · exact absurd (Finset.mem_singleton.1 (Finsupp.support_single_subset h)) hxj
  rw [monomial_erase (ν + Finsupp.single j k) j hlt, erase_add_single hj k]
  simp [hj]

/-- The product of a power of a smaller variable and a combination of monomials is a combination
of monomials. -/
theorem variablePower_mul_mem_repSubmodule {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    [LinearOrder G.Variable] {S : Finset G.Variable} {j : G.Variable}
    (hmin : ∀ x ∈ S, j < x) {T : Finset G.Variable}
    (hT : ∀ a : G.Variable, a ∈ T ↔ a = j ∨ a ∈ S) (k n : ℕ)
    (hk : Odd (G.varDegree j) → k ≤ 1) {b : A} (hb : b ∈ G.repSubmodule S n) :
    G.variablePower j k * b ∈ G.repSubmodule T (n + k * G.varDegree j) := by
  obtain ⟨c, hc, rfl⟩ := mem_repSubmodule_iff.1 hb
  have hinj : Function.Injective fun ν : G.Variable →₀ ℕ ↦ ν + Finsupp.single j k :=
    fun _ _ h ↦ by simpa using h
  have hsupp : ∀ ν ∈ c.support, ∀ x ∈ ν.support, j < x := fun ν hν x hx ↦
    hmin x ((hc ν hν).2.2 hx)
  have hzero : ∀ ν ∈ c.support, ν j = 0 := fun ν hν ↦
    Finsupp.notMem_support_iff.1 fun h ↦ absurd (hsupp ν hν j h) (lt_irrefl j)
  refine mem_repSubmodule_iff.2
    ⟨Finsupp.mapDomain (fun ν ↦ ν + Finsupp.single j k) c, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hμ)
    refine ⟨(hc ν hν).1.add_single (hzero ν hν) hk, ?_, ?_⟩
    · rw [weight_add_single (hzero ν hν) k, (hc ν hν).2.1]
    · intro x hx
      rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
      · exact (hT x).2 (Or.inr ((hc ν hν).2.2 h))
      · exact (hT x).2 (Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset h)))
  · rw [monomialSumMap_apply, Finsupp.sum_mapDomain_index_inj hinj, monomialSumMap_apply,
      Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    rw [← mul_assoc, variablePower_mul_monomial (hsupp ν hν) k]

private theorem stageGrade_empty_le_repSubmodule {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    [LinearOrder G.Variable] (n : ℕ) : G.stageGrade ∅ n ≤ G.repSubmodule ∅ n := by
  intro x hx
  obtain ⟨p, rfl⟩ := G.mem_stage_empty_iff.1 hx.2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h := G.monomial_mul_mem_repSubmodule (S := ∅) (n := 0) (ν := 0)
      ⟨G.isAdmissible_zero, G.weight_zero, by simp⟩ p
    rwa [monomial_zero, one_mul] at h
  · rw [eq_zero_of_mem_grade_of_mem_grade hn.ne' hx.1 (G.coefficient_mem p)]
    exact Submodule.zero_mem _

/-- The homogeneous elements of a stage are combinations of the monomials in its variables. -/
theorem stageGrade_le_repSubmodule {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    [LinearOrder G.Variable] (S : Finset G.Variable) :
    ∀ n : ℕ, G.stageGrade S n ≤ G.repSubmodule S n := by
  induction S using Finset.induction_on_min with
  | empty => exact stageGrade_empty_le_repSubmodule
  | insert j S hmin ih =>
    intro n x hx
    have hT : ∀ a : G.Variable, a ∈ insert j S ↔ a = j ∨ a ∈ S := fun _ ↦ Finset.mem_insert
    obtain ⟨K, b, hKn, hK, hb, rfl⟩ :=
      exists_eq_sum_variablePower_mul (fun h ↦ (hmin j h).false) hT hx
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have h := variablePower_mul_mem_repSubmodule hmin hT k (n - k * G.varDegree j)
      (hK k hk) (ih _ (hb k hk))
    rwa [Nat.sub_add_cancel (hKn k hk)] at h

/-! ### Linear independence of the monomials -/

private def sliceCoeff {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    (c : (G.Variable →₀ ℕ) →₀ P) (j : G.Variable) (k : ℕ) : (G.Variable →₀ ℕ) →₀ P :=
  Finsupp.mapDomain (fun ν ↦ ν.erase j) (c.filter fun ν ↦ ν j = k)

private theorem monomialSumMap_sliceCoeff {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    [LinearOrder G.Variable] (c : (G.Variable →₀ ℕ) →₀ P) (j : G.Variable) (k : ℕ) :
    G.monomialSumMap (sliceCoeff c j k) =
      ∑ ν ∈ c.support.filter fun ν ↦ ν j = k, G.monomial (ν.erase j) * ι (c ν) := by
  rw [monomialSumMap_apply, sliceCoeff,
    Finsupp.sum_mapDomain_index (by simp) (by simp [mul_add]), Finsupp.sum,
    Finsupp.support_filter]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  rw [Finsupp.filter_apply_pos (fun μ : G.Variable →₀ ℕ ↦ μ j = k) c
    (Finset.mem_filter.1 hν).2]

private theorem sliceCoeff_eq_zero {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    (c : (G.Variable →₀ ℕ) →₀ P) (j : G.Variable) {k : ℕ}
    (hk : k ∉ c.support.image fun ν ↦ ν j) : sliceCoeff c j k = 0 := by
  have hf : (c.filter fun ν ↦ ν j = k) = 0 :=
    (Finsupp.filter_eq_zero_iff _ _).2 fun ν hν ↦ by
      by_contra h
      exact hk (Finset.mem_image.2 ⟨ν, Finsupp.mem_support_iff.2 h, hν⟩)
  rw [sliceCoeff, hf, Finsupp.mapDomain_zero]

private theorem sliceCoeff_apply {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    (c : (G.Variable →₀ ℕ) →₀ P) (j : G.Variable) (ν : G.Variable →₀ ℕ) :
    sliceCoeff c j (ν j) (ν.erase j) = c ν := by
  have hinj : Set.InjOn (fun μ : G.Variable →₀ ℕ ↦ μ.erase j) {μ | μ j = ν j} := by
    intro μ₁ h₁ μ₂ h₂ h
    rw [← Finsupp.single_add_erase j μ₁, ← Finsupp.single_add_erase j μ₂, h₁, h₂]
    exact congrArg _ h
  refine (Finsupp.mapDomain_apply' {μ | μ j = ν j} (c.filter fun μ ↦ μ j = ν j) (fun μ hμ ↦ ?_)
    hinj rfl).trans (Finsupp.filter_apply_pos _ c rfl)
  rw [Finsupp.support_filter] at hμ
  exact (Finset.mem_filter.1 hμ).2

private theorem isStageExponent_of_mem_support_sliceCoeff
    {G : GradedDividedPowerPolynomial Aᵢ γ ι} {S T : Finset G.Variable} {j : G.Variable}
    (hT : ∀ a : G.Variable, a ∈ T ↔ a = j ∨ a ∈ S) {n : ℕ} {c : (G.Variable →₀ ℕ) →₀ P}
    (hc : ∀ ν ∈ c.support, G.IsStageExponent T n ν) (k : ℕ) :
    ∀ μ ∈ (sliceCoeff c j k).support, G.IsStageExponent S (n - k * G.varDegree j) μ := by
  classical
  intro μ hμ
  obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hμ)
  rw [Finsupp.support_filter, Finset.mem_filter] at hν
  obtain ⟨hνc, rfl⟩ := hν
  obtain ⟨h₁, h₂, h₃⟩ := hc ν hνc
  refine ⟨h₁.erase j, ?_, fun x hx ↦ ?_⟩
  · rw [← h₂, weight_erase ν j, Nat.add_sub_cancel_left]
  · rw [Finsupp.support_erase] at hx
    exact ((hT x).1 (h₃ (Finset.mem_of_mem_erase hx))).resolve_left (Finset.ne_of_mem_erase hx)

private theorem monomialSumMap_eq_sum_sliceCoeff {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    [LinearOrder G.Variable] {j : G.Variable} {c : (G.Variable →₀ ℕ) →₀ P}
    (hc : ∀ ν ∈ c.support, ∀ x ∈ ν.support, x ≠ j → j < x) :
    G.monomialSumMap c = ∑ k ∈ c.support.image (fun ν ↦ ν j),
      G.variablePower j k * G.monomialSumMap (sliceCoeff c j k) := by
  rw [monomialSumMap_apply, Finsupp.sum,
    ← Finset.sum_fiberwise_of_maps_to (g := fun ν : G.Variable →₀ ℕ ↦ ν j)
      (fun ν hν ↦ Finset.mem_image_of_mem _ hν)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [monomialSumMap_sliceCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  obtain ⟨hνc, rfl⟩ := Finset.mem_filter.1 hν
  rw [← mul_assoc, ← monomial_erase ν j (hc ν hνc)]

private theorem eq_zero_of_isStageExponent_empty {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    [LinearOrder G.Variable] {n : ℕ} {c : (G.Variable →₀ ℕ) →₀ P}
    (hc : ∀ ν ∈ c.support, G.IsStageExponent ∅ n ν) (h : G.monomialSumMap c = 0) : c = 0 := by
  have hc' : c = Finsupp.single 0 (c 0) := Finsupp.support_subset_singleton.1 fun ν hν ↦
    Finset.mem_singleton.2 (Finsupp.support_eq_empty.1 (Finset.subset_empty.1 (hc ν hν).2.2))
  rw [hc', monomialSumMap_single, monomial_zero, one_mul] at h
  rw [hc', (map_eq_zero_iff ι G.coefficient_injective).1 h, Finsupp.single_zero]

/-- The monomials of a given degree in the variables of a stage are linearly independent over the
coefficients. -/
theorem eq_zero_of_monomialSumMap_eq_zero {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    [LinearOrder G.Variable] (S : Finset G.Variable) :
    ∀ (n : ℕ) (c : (G.Variable →₀ ℕ) →₀ P),
      (∀ ν ∈ c.support, G.IsStageExponent S n ν) → G.monomialSumMap c = 0 → c = 0 := by
  induction S using Finset.induction_on_min with
  | empty => exact fun n c ↦ eq_zero_of_isStageExponent_empty
  | insert j S hmin ih =>
    intro n c hc h0
    have hT : ∀ a : G.Variable, a ∈ insert j S ↔ a = j ∨ a ∈ S := fun _ ↦ Finset.mem_insert
    have hsl := isStageExponent_of_mem_support_sliceCoeff hT hc
    rw [monomialSumMap_eq_sum_sliceCoeff fun ν hν x hx hxj ↦
      hmin x (((hT x).1 ((hc ν hν).2.2 hx)).resolve_left hxj)] at h0
    have h := eq_zero_of_sum_variablePower_mul_eq_zero (n := n) (fun h ↦ (hmin j h).false) hT
      (fun k hk ho ↦ by
        obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hk
        exact (hc ν hν).1 j ho)
      (fun k ↦ repSubmodule_le_stageGrade S _ (mem_repSubmodule_iff.2 ⟨_, hsl k, rfl⟩))
      (fun k hk ↦ by rw [sliceCoeff_eq_zero c j hk, map_zero]) h0
    refine Finsupp.ext fun ν ↦ ?_
    rw [← sliceCoeff_apply c j ν, ih _ _ (hsl (ν j)) (h (ν j)), Finsupp.zero_apply,
      Finsupp.zero_apply]

/-! ### The basis of a homogeneous part -/

/-- A combination of monomials of degree $n$ has degree $n$. -/
theorem monomialSumMap_mem_grade {G : GradedDividedPowerPolynomial Aᵢ γ ι}
    [LinearOrder G.Variable] {n : ℕ} {c : (G.Variable →₀ ℕ) →₀ P}
    (hc : ∀ ν ∈ c.support, ν ∈ G.monomialSet n) : G.monomialSumMap c ∈ Aᵢ n := by
  rw [monomialSumMap_apply]
  exact Submodule.sum_mem _ fun ν hν ↦
    monomial_mul_coeff_mem_grade (hc ν hν).1 (hc ν hν).2 _

/-- An element of degree $n$ is a combination of monomials of degree $n$. -/
theorem exists_monomialSumMap_eq (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    [LinearOrder G.Variable] (n : ℕ) {x : A} (hx : x ∈ Aᵢ n) :
    ∃ c : (G.Variable →₀ ℕ) →₀ P,
      (∀ ν ∈ c.support, ν ∈ G.monomialSet n) ∧ G.monomialSumMap c = x := by
  obtain ⟨S, hS⟩ := G.finite_support x
  obtain ⟨c, hc, hcx⟩ := mem_repSubmodule_iff.1 (stageGrade_le_repSubmodule S n ⟨hx, hS⟩)
  exact ⟨c, fun ν hν ↦ ⟨(hc ν hν).1, (hc ν hν).2.1⟩, hcx⟩

/-- The monomials of degree $n$ are linearly independent over the coefficients. -/
theorem eq_zero_of_monomialSumMap_eq_zero_of_mem_monomialSet
    (G : GradedDividedPowerPolynomial Aᵢ γ ι) [LinearOrder G.Variable] (n : ℕ)
    (c : (G.Variable →₀ ℕ) →₀ P) (hc : ∀ ν ∈ c.support, ν ∈ G.monomialSet n)
    (h0 : G.monomialSumMap c = 0) : c = 0 := by
  classical
  refine eq_zero_of_monomialSumMap_eq_zero (c.support.biUnion fun ν ↦ ν.support) n c
    (fun ν hν ↦ ?_) h0
  exact ⟨(hc ν hν).1, (hc ν hν).2, fun x hx ↦ Finset.mem_biUnion.2 ⟨ν, hν, hx⟩⟩

/-- The families of coefficients supported on the monomials of degree $n$. -/
def monomialCoeff (G : GradedDividedPowerPolynomial Aᵢ γ ι) (n : ℕ) :
    Submodule R ((G.Variable →₀ ℕ) →₀ P) :=
  Finsupp.supported P R (G.monomialSet n)

/-- The linear map from these families to the degree $n$ part. -/
def gradeExpansion (G : GradedDividedPowerPolynomial Aᵢ γ ι) [LinearOrder G.Variable]
    (n : ℕ) : ↥(G.monomialCoeff n) →ₗ[R] ↥(Aᵢ n) :=
  LinearMap.codRestrict (Aᵢ n) (G.monomialSumMap.comp (G.monomialCoeff n).subtype)
    fun c ↦ monomialSumMap_mem_grade fun _ hν ↦
      (Finsupp.mem_supported R (c : (G.Variable →₀ ℕ) →₀ P)).1 c.2 hν

/-- Its values are the sums of the monomials with the given coefficients. -/
@[simp]
theorem coe_gradeExpansion (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    [LinearOrder G.Variable] (n : ℕ) (c : ↥(G.monomialCoeff n)) :
    (G.gradeExpansion n c : A) = G.monomialSumMap (c : (G.Variable →₀ ℕ) →₀ P) := rfl

/-- The linear map is bijective. -/
theorem gradeExpansion_bijective (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    [LinearOrder G.Variable] (n : ℕ) : Function.Bijective (G.gradeExpansion n) := by
  refine ⟨fun c₁ c₂ h ↦ Subtype.ext (sub_eq_zero.1 ?_), fun x ↦ ?_⟩
  · refine G.eq_zero_of_monomialSumMap_eq_zero_of_mem_monomialSet n _ (fun ν hν ↦ ?_) ?_
    · rcases Finset.mem_union.1 (Finsupp.support_sub hν) with h' | h'
      · exact (Finsupp.mem_supported R _).1 c₁.2 h'
      · exact (Finsupp.mem_supported R _).1 c₂.2 h'
    · rw [map_sub, ← coe_gradeExpansion, ← coe_gradeExpansion, h, sub_self]
  · obtain ⟨c, hc, hcx⟩ := G.exists_monomialSumMap_eq n x.2
    exact ⟨⟨c, (Finsupp.mem_supported R c).2 fun ν hν ↦ hc ν hν⟩, Subtype.ext hcx⟩

/-- The monomials of degree $n$ are a basis of the degree $n$ part over the coefficients. -/
def gradeEquiv (G : GradedDividedPowerPolynomial Aᵢ γ ι) [LinearOrder G.Variable]
    (n : ℕ) : (G.Monomials n →₀ P) ≃ₗ[R] ↥(Aᵢ n) :=
  (Finsupp.supportedEquivFinsupp (M := P) (R := R) (G.monomialSet n)).symm.trans
    (LinearEquiv.ofBijective (G.gradeExpansion n) (G.gradeExpansion_bijective n))

/-- The part of degree $0$ is the image of $P$. -/
theorem mem_grade_zero_iff_exists_coefficient (G : GradedDividedPowerPolynomial Aᵢ γ ι) (a : A) :
    a ∈ Aᵢ 0 ↔ ∃ p : P, ι p = a := by
  let _ : LinearOrder G.Variable := IsWellOrder.linearOrder WellOrderingRel
  refine ⟨fun ha ↦ ?_, fun ⟨p, hp⟩ ↦ hp ▸ G.coefficient_mem p⟩
  obtain ⟨c, hc, rfl⟩ := G.exists_monomialSumMap_eq 0 ha
  have h : c = Finsupp.single 0 (c 0) := by
    refine Finsupp.eq_single_iff.2 ⟨fun ν hν ↦ Finset.mem_singleton.2 ?_, rfl⟩
    refine Finsupp.ext fun j ↦ apply_eq_zero_of_weight_lt ?_
    exact (hc ν hν).2.trans_lt (G.varDegree_pos j)
  exact ⟨c 0, by rw [h]; simp⟩

/-- If the coefficients are free over $R$, so is the degree $n$ part. -/
@[stacks 09PN "freeness of the homogeneous pieces"]
theorem free_grade (G : GradedDividedPowerPolynomial Aᵢ γ ι) [Module.Free R P] (n : ℕ) :
    Module.Free R ↥(Aᵢ n) := by
  let _ : LinearOrder G.Variable := IsWellOrder.linearOrder WellOrderingRel
  exact Module.Free.of_equiv (G.gradeEquiv n)

/-- If the coefficients are finite over $R$ and there are finitely many variables in each degree,
the degree $n$ part is finite over $R$. -/
@[stacks 09PN "finiteness of the homogeneous pieces"]
theorem finite_grade (G : GradedDividedPowerPolynomial Aᵢ γ ι) [Module.Finite R P]
    [∀ i : ℕ, Finite (G.indices i)] (n : ℕ) : Module.Finite R ↥(Aᵢ n) := by
  let _ : LinearOrder G.Variable := IsWellOrder.linearOrder WellOrderingRel
  have : Finite (G.Monomials n) := G.finite_monomials n
  exact Module.Finite.equiv (G.gradeEquiv n)

end

end GradedDividedPowerPolynomial

end DividedPowers.TateResolution
