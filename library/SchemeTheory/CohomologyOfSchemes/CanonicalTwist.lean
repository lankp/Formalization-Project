/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/CanonicalTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyMonomial

/-!
# Cohomology of `𝒪(-n-1)` on projective space

For a commutative ring `R` one has `Hⁿ(ℙⁿ_R, 𝒪(-n-1)) ≅ R`, with generator `1/(T₀ ⋯ Tₙ)`, and
`H^q(ℙⁿ_R, 𝒪(-n-1)) = 0` for `q ≠ n`.  The modules `𝒪(-1), …, 𝒪(-n)` have no cohomology.

## Main definitions

* `DCAG.ProjectiveSpace.Cohomology.twistCohomologyCanonicalIsoCoeff`: the isomorphism with `R`.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.isZero_twistCohomology_canonical`: the vanishing for `𝒪(-n-1)`.
* `DCAG.ProjectiveSpace.Cohomology.isZero_twistCohomology_of_neg_le`: the vanishing for `𝒪(d)`,
  `-n ≤ d < 0`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01XT

## Tags

projective space, canonical sheaf, Serre's computation
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.ProjectiveSpace.Cohomology

/-! ### The monomial `1/(T₀ ⋯ Tₙ)` -/

/-- The sum of `n + 1` numbers `-1` is `-n - 1`. -/
private theorem sum_const_neg_one (n : ℕ) : ∑ _j : Fin (n + 1), (-1 : ℤ) = -(n : ℤ) - 1 := by
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  push_cast
  ring

/-- All exponents of the monomial `1/(T₀ ⋯ Tₙ)` are negative, and its degree is `-n - 1`. -/
theorem mem_negativeLaurentMonomials_canonical (n : ℕ) :
    (fun _ ↦ (-1 : ℤ)) ∈ negativeLaurentMonomials n (-(n : ℤ) - 1) := by
  exact (mem_negativeLaurentMonomials).2 ⟨sum_const_neg_one n, fun _ ↦ by norm_num⟩

/-- The only monomial of degree `-n - 1` with negative exponents is `1/(T₀ ⋯ Tₙ)`. -/
theorem negativeLaurentMonomials_canonical (n : ℕ) :
    negativeLaurentMonomials n (-(n : ℤ) - 1) = {fun _ ↦ (-1 : ℤ)} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_negativeLaurentMonomials_canonical n, ?_⟩
  rintro e he
  obtain ⟨hsum, hneg⟩ := (mem_negativeLaurentMonomials).1 he
  funext i
  by_contra hi
  have hlt : e i < -1 := by have := hneg i; lia
  have hsum' : (∑ j, e j) < ∑ _j : Fin (n + 1), (-1 : ℤ) :=
    Finset.sum_lt_sum (fun j _ ↦ by have := hneg j; lia) ⟨i, Finset.mem_univ i, hlt⟩
  rw [hsum, sum_const_neg_one] at hsum'
  lia

/-- There is at most one monomial of degree `-n - 1` with negative exponents. -/
theorem subsingleton_negativeLaurentMonomials_canonical (n : ℕ) :
    Subsingleton ↥(negativeLaurentMonomials n (-(n : ℤ) - 1)) := by
  constructor
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  rw [negativeLaurentMonomials_canonical] at ha hb
  exact Subtype.ext (ha.trans hb.symm)

/-! ### The trace isomorphism -/

/-- The free module on the monomials of degree `-n - 1` with negative exponents is `R`. -/
def negativeTwistPartCanonicalEquiv (R : Type u) [CommRing R] (n : ℕ) :
    negativeTwistPart R n (-(n : ℤ) - 1) ≃ₗ[R] R :=
  letI := subsingleton_negativeLaurentMonomials_canonical n
  (negativeTwistPartEquivFinsupp R n (-(n : ℤ) - 1)).trans
    (Finsupp.uniqueLinearEquiv R R
      (⟨_, mem_negativeLaurentMonomials_canonical n⟩ :
        ↥(negativeLaurentMonomials n (-(n : ℤ) - 1))))

/-- The isomorphism `Hⁿ(ℙⁿ_R, 𝒪(-n-1)) ≅ R` that takes `1/(T₀ ⋯ Tₙ)` to `1`. -/
def twistCohomologyCanonicalIsoCoeff (R : Type u) [CommRing R] (n : ℕ) :
    twistCohomology R n (-(n : ℤ) - 1) n ≅ ModuleCat.of R R :=
  twistCohomologyIsoNegative R n (-(n : ℤ) - 1) (by lia) ≪≫
    LinearEquiv.toModuleIso (negativeTwistPartCanonicalEquiv R n)

/-- For `d < 0` and `q ≠ n` one has `H^q(ℙⁿ_R, 𝒪(d)) = 0`. -/
private theorem isZero_twistCohomology_of_neg_of_ne (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (hd : d < 0) (q : ℕ) (hq : q ≠ n) : IsZero (twistCohomology R n d q) :=
  isZero_twistCohomology R n d q (by
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · lia
    · exact hq h)

/-- For `q ≠ n` one has `H^q(ℙⁿ_R, 𝒪(-n-1)) = 0`. -/
theorem isZero_twistCohomology_canonical (R : Type u) [CommRing R] (n : ℕ) (q : ℕ) (hq : q ≠ n) :
    IsZero (twistCohomology R n (-(n : ℤ) - 1) q) :=
  isZero_twistCohomology_of_neg_of_ne R n _ (by lia) q hq

/-! ### The twists without cohomology -/

/-- For `-n ≤ d < 0` and all `q` one has `H^q(ℙⁿ_R, 𝒪(d)) = 0`. -/
theorem isZero_twistCohomology_of_neg_le (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (hd₁ : -(n : ℤ) ≤ d) (hd₂ : d < 0) (q : ℕ) :
    IsZero (twistCohomology R n d q) := by
  by_cases hq : q = n
  · subst hq
    refine (twistCohomologyIsoNegative R q d hd₂).isZero_iff.2 ?_
    have : Subsingleton (negativeTwistPart R q d) := by
      rw [negativeTwistPart_eq_bot_of_le R q d hd₁]
      infer_instance
    exact ModuleCat.isZero_of_subsingleton _
  · exact isZero_twistCohomology_of_neg_of_ne R n d hd₂ q hq

end DCAG.ProjectiveSpace.Cohomology
