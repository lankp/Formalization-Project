/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/NoetherianCycles.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedBasis
public import Preliminaries.DividedPowerAlgebra.TateResolution.Homology.GradedAlgebra

/-!
# Finite generation of the cycles over the coefficients

Let $A$ be a graded divided power polynomial algebra over a commutative algebra $P$ of degree $0$,
with finitely many variables in each degree. Then $A_n$ is a finitely generated $P$-module, and if
$P$ is Noetherian and $A$ has a differential, then so is the module of cycles of degree $n$.

## Main definitions

* `DividedPowers.TateResolution.coefficientAlgebra`: $A$ as an algebra over $P$.
* `DividedPowers.TateResolution.coefficientGrade`,
  `DividedPowers.TateResolution.coefficientCycles`: the $P$-modules of elements and of cycles of
  degree $n$.

## Main results

* `DividedPowers.TateResolution.GradedDividedPowerPolynomial.fg_coefficientGrade`: $A_n$ is
  finitely generated over $P$.
* `DividedPowers.TateResolution.exists_finite_spanning_cycles`: finitely many cycles generate the
  cycles of degree $n$.

## References

* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w

section Grade

variable {R : Type u} {P : Type v} {A : Type w}
  [CommRing R] [CommRing P] [Ring A] [Algebra R A] [Algebra P A]
  (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]

/-- The part of degree $n$ as a $P$-module, for $P$ of degree $0$. -/
def coefficientGrade (h0 : ∀ p : P, algebraMap P A p ∈ Aᵢ 0) (n : ℕ) :
    Submodule P A where
  carrier := Aᵢ n
  zero_mem' := Submodule.zero_mem _
  add_mem' hx hy := Submodule.add_mem _ hx hy
  smul_mem' p x hx := by
    rw [Algebra.smul_def]
    simpa using SetLike.GradedMul.mul_mem (h0 p) hx

end Grade

section Commute

variable {R : Type u} {P : Type v} {A : Type w}
  [CommRing R] [CommRing P] [Ring A] [Algebra R A] [Algebra P A]
  (Aᵢ : ℕ → Submodule R A) [IsStrictlyGradedComm Aᵢ]

/-- A coefficient commutes with every homogeneous element. -/
theorem coefficient_commute (h0 : ∀ p : P, algebraMap P A p ∈ Aᵢ 0) {m : ℕ} (p : P)
    {x : A} (hx : x ∈ Aᵢ m) : x * algebraMap P A p = p • x := by
  rw [Algebra.smul_def]
  simpa using (IsStrictlyGradedComm.graded_comm (R := R) (h0 p) hx).symm

end Commute

section CoefficientAlgebra

variable {R : Type u} {P : Type v} {A : Type w}
  [CommRing R] [CommRing P] [Ring A] [Algebra R P] [Algebra R A]
  (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]

/-- An element of degree $0$ is central. -/
theorem commute_of_mem_grade_zero {a : A} (ha : a ∈ Aᵢ 0) (x : A) : a * x = x * a :=
  evenPart_mul_comm Aᵢ (Submodule.mem_iSup_of_mem 0 ha) x

/-- The $P$-algebra structure given by a homomorphism from $P$ to the part of degree $0$. It depends
on the homomorphism and is not an instance. -/
@[instance_reducible]
def coefficientAlgebra (ι : P →ₐ[R] A) (h0 : ∀ p : P, ι p ∈ Aᵢ 0) : Algebra P A :=
  ι.toRingHom.toAlgebra' fun p x ↦ commute_of_mem_grade_zero Aᵢ (h0 p) x

/-- The structure homomorphism of this $P$-algebra is the given one. -/
theorem algebraMap_coefficientAlgebra (ι : P →ₐ[R] A) (h0 : ∀ p : P, ι p ∈ Aᵢ 0) :
    @algebraMap P A _ _ (coefficientAlgebra Aᵢ ι h0) = ι.toRingHom := rfl

end CoefficientAlgebra

section Differential

variable {R : Type u} {P : Type v} {A : Type w}
  [CommRing R] [CommRing P] [Ring A] [Algebra R A] [Algebra P A]
  (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] (d : A →ₗ[R] A)
  [IsDifferentialGradedAlgebra Aᵢ d]

/-- The differential is $P$-linear on homogeneous elements. -/
theorem map_coefficient_smul (h0 : ∀ p : P, algebraMap P A p ∈ Aᵢ 0) {m : ℕ} (p : P)
    {x : A} (hx : x ∈ Aᵢ m) : d (p • x) = p • d x := by
  rw [Algebra.smul_def, Algebra.smul_def,
    IsDifferentialGradedAlgebra.leibniz (𝒜 := Aᵢ) (d := d) (h0 p) hx,
    IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := Aᵢ) (d := d) (h0 p)]
  simp

/-- The cycles of degree $n$ as a $P$-module. -/
def coefficientCycles (h0 : ∀ p : P, algebraMap P A p ∈ Aᵢ 0) (n : ℕ) :
    Submodule P A where
  carrier := {x : A | x ∈ Aᵢ n ∧ d x = 0}
  zero_mem' := ⟨Submodule.zero_mem _, map_zero d⟩
  add_mem' hx hy := ⟨Submodule.add_mem _ hx.1 hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩
  smul_mem' p x hx :=
    ⟨(coefficientGrade Aᵢ h0 n).smul_mem p hx.1, by
      rw [map_coefficient_smul Aᵢ d h0 p hx.1, hx.2, smul_zero]⟩

/-- The cycles of degree $n$ have degree $n$. -/
theorem coefficientCycles_le_coefficientGrade
    (h0 : ∀ p : P, algebraMap P A p ∈ Aᵢ 0) (n : ℕ) :
    coefficientCycles Aᵢ d h0 n ≤ coefficientGrade Aᵢ h0 n :=
  fun _ hx ↦ hx.1

end Differential

section Presentation

variable {R : Type u} {P : Type v} {A : Type w}
  [CommRing R] [CommRing P] [Ring A] [Algebra R P] [Algebra R A] [Algebra P A]
  (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
  {γ : DividedPowerStructure Aᵢ} {ι : P →ₐ[R] A}

namespace GradedDividedPowerPolynomial

/-- A monomial of degree `n` times a coefficient on the right is the coefficient scalar multiple. -/
private theorem monomial_mul_eq_smul (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    [LinearOrder G.Variable] (h0 : ∀ p : P, algebraMap P A p ∈ Aᵢ 0)
    (hι : ∀ p : P, algebraMap P A p = ι p) {n : ℕ} {ν : G.Variable →₀ ℕ}
    (hν : G.monomial ν ∈ Aᵢ n) (p : P) : G.monomial ν * ι p = p • G.monomial ν := by
  rw [← hι, coefficient_commute Aᵢ h0 p hν]

/-- The part of degree $n$ is finitely generated over $P$ if there are finitely many variables in
each degree. -/
@[stacks 09PN "finite generation of the homogeneous pieces over the coefficients"]
theorem fg_coefficientGrade (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    [∀ i : ℕ, Finite (G.indices i)] (h0 : ∀ p : P, algebraMap P A p ∈ Aᵢ 0)
    (hι : ∀ p : P, algebraMap P A p = ι p) (n : ℕ) :
    (coefficientGrade Aᵢ h0 n).FG := by
  classical
  let _ : LinearOrder G.Variable := IsWellOrder.linearOrder WellOrderingRel
  have hmono : ∀ ν ∈ G.monomialSet n, G.monomial ν ∈ Aᵢ n := fun ν hν ↦
    hν.2 ▸ monomial_mem_grade (G := G) hν.1
  refine Submodule.fg_def.2 ⟨G.monomial '' G.monomialSet n,
    (Set.finite_coe_iff.1 (G.finite_monomials n)).image _, le_antisymm (Submodule.span_le.2 ?_) ?_⟩
  · rintro x ⟨ν, hν, rfl⟩
    exact hmono ν hν
  · intro x hx
    obtain ⟨c, hc, hcx⟩ := G.exists_monomialSumMap_eq n hx
    rw [← hcx, monomialSumMap_apply]
    refine Submodule.sum_mem _ fun ν hν ↦ ?_
    refine Set.mem_of_eq_of_mem (G.monomial_mul_eq_smul Aᵢ h0 hι (hmono ν (hc ν hν)) _) ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ (hc ν hν)))

end GradedDividedPowerPolynomial

variable (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra Aᵢ d]

/-- The module of cycles of degree $n$ is finitely generated over $P$ if $P$ is Noetherian and there
are finitely many variables in each degree. -/
theorem fg_coefficientCycles (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    [∀ i : ℕ, Finite (G.indices i)] [IsNoetherianRing P]
    (h0 : ∀ p : P, algebraMap P A p ∈ Aᵢ 0) (hι : ∀ p : P, algebraMap P A p = ι p) (n : ℕ) :
    (coefficientCycles Aᵢ d h0 n).FG :=
  (G.fg_coefficientGrade Aᵢ h0 hι n).of_le (coefficientCycles_le_coefficientGrade Aᵢ d h0 n)

/-- If $P$ is Noetherian and there are finitely many variables in each degree, then finitely many
cycles of degree $n$ generate all of them over $P$. -/
@[stacks 09PN "a finite generating family of the cycles of a degree"]
theorem exists_finite_spanning_cycles (G : GradedDividedPowerPolynomial Aᵢ γ ι)
    [∀ i : ℕ, Finite (G.indices i)] [IsNoetherianRing P]
    (h0 : ∀ p : P, algebraMap P A p ∈ Aᵢ 0) (hι : ∀ p : P, algebraMap P A p = ι p) (n : ℕ) :
    ∃ s : Finset A, (∀ y ∈ s, y ∈ Aᵢ n ∧ d y = 0) ∧
      ∀ x : A, x ∈ Aᵢ n → d x = 0 → ∃ c : A → P, ∑ y ∈ s, c y • y = x := by
  obtain ⟨s, hs⟩ := fg_coefficientCycles Aᵢ d G h0 hι n
  refine ⟨s, fun y hy ↦ hs.le (Submodule.subset_span hy), fun x hx hdx ↦ ?_⟩
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1
    (hs.ge (show x ∈ coefficientCycles Aᵢ d h0 n from ⟨hx, hdx⟩))
  exact ⟨c, hc⟩

end Presentation

end DividedPowers.TateResolution
