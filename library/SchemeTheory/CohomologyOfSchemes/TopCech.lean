/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/TopCech.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.TopDegree

/-!
# Laurent monomials with negative exponents

## Main definitions

* `DCAG.ProjectiveSpace.Cohomology.negativeLaurentMonomialsEquiv`: the bijection `e ↦ -e - 1` of the
  Laurent monomials of degree `d` with negative exponents with the monomials of degree `-d - (n +
  1)`.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
-/

@[expose] public noncomputable section

open Finsupp

universe u

namespace DCAG.ProjectiveSpace.Cohomology

variable {R : Type u} [CommRing R] {n : ℕ} {d : ℤ}

/-- The sum of the entries `-eᵢ - 1` is `-∑ eᵢ - (n + 1)`. -/
private theorem sum_neg_sub_one (n : ℕ) (e : Fin (n + 1) → ℤ) :
    (∑ i, (-(e i) - 1)) = -(∑ i, e i) - ((n : ℤ) + 1) := by
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-- The bijection `e ↦ -e - 1` of the Laurent monomials of degree `d` with negative exponents with
the monomials of degree `-d - (n + 1)`. -/
def negativeLaurentMonomialsEquiv (n : ℕ) (d : ℤ) :
    negativeLaurentMonomials n d ≃
      laurentMonomials n (-d - ((n : ℤ) + 1)) (∅ : Set (Fin (n + 1))) where
  toFun e := ⟨fun i => -(e.1 i) - 1, by
    refine ⟨?_, fun i _ => ?_⟩
    · rw [sum_neg_sub_one, (mem_negativeLaurentMonomials.1 e.2).1]
    · have := (mem_negativeLaurentMonomials.1 e.2).2 i
      dsimp only
      lia⟩
  invFun e := ⟨fun i => -(e.1 i) - 1, by
    refine ⟨?_, fun i => ?_⟩
    · rw [sum_neg_sub_one, (mem_laurentMonomials.1 e.2).1]
      ring
    · have := (mem_laurentMonomials.1 e.2).2 i (by simp)
      dsimp only
      lia⟩
  left_inv e := Subtype.ext (funext fun i => by change -(-(e.1 i) - 1) - 1 = e.1 i; ring)
  right_inv e := Subtype.ext (funext fun i => by change -(-(e.1 i) - 1) - 1 = e.1 i; ring)

end DCAG.ProjectiveSpace.Cohomology

end
