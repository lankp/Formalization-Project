/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/MvPolynomial/Augmentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Different.Formula.SquarePresentation
public import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria

/-!
# The augmentation of a polynomial algebra

Let `P = k[x₁, …, x_r]`, with augmentation `P → k`, `x_i ↦ 0`.

## Main results

* `MvPolynomial.ker_aeval_zero`: the kernel of the augmentation is `(x₁, …, x_r)`.
* `Koszul.isKoszulRegular_mvPolynomial_X`: the variables form a Koszul-regular sequence.

## References

* [Stacks Project, Tag 07D2](https://stacks.math.columbia.edu/tag/07D2)
* [Stacks Project, Tag 00SP](https://stacks.math.columbia.edu/tag/00SP)
* [Stacks Project, Tag 0660](https://stacks.math.columbia.edu/tag/0660)
* [Stacks Project, Tag 08QQ](https://stacks.math.columbia.edu/tag/08QQ)
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u

namespace MvPolynomial

/-- A polynomial is congruent to the constant `p(0)` modulo `(x₁, …, x_r)`, so it lies in the kernel
of `p ↦ p(0)` if and only if it lies in that ideal. -/
theorem ker_aeval_zero (k : Type u) [CommRing k] (r : ℕ) :
    RingHom.ker (MvPolynomial.aeval (0 : Fin r → k) :
        MvPolynomial (Fin r) k →ₐ[k] k).toRingHom =
      Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) k)) := by
  set J : Ideal (MvPolynomial (Fin r) k) :=
    Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) k)) with hJ
  have key (p : MvPolynomial (Fin r) k) :
      p - MvPolynomial.C (MvPolynomial.aeval (0 : Fin r → k) p) ∈ J := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simpa only [map_add, sub_add_sub_comm] using J.add_mem hp hq
    | mul_X p i hp => simpa using J.mul_mem_left p (Ideal.subset_span ⟨i, rfl⟩)
  refine le_antisymm (fun p hp ↦ ?_) ?_
  · simpa only [show MvPolynomial.aeval (0 : Fin r → k) p = 0 from hp, map_zero, sub_zero]
      using key p
  · rw [hJ, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]

end MvPolynomial

namespace Koszul

/-- The variables of a polynomial ring over a commutative ring form a Koszul-regular sequence. See
also [SGA, 6 VII 1.2]. -/
theorem isKoszulRegular_mvPolynomial_X (k : Type u) [CommRing k] (r : ℕ) :
    IsKoszulRegular (MvPolynomial.X : Fin r → MvPolynomial (Fin r) k) :=
  let P : Algebra.Presentation k k (Fin r) (Fin r) :=
    { val := 0
      σ' := MvPolynomial.C
      aeval_val_σ' := by simp
      algebra := (MvPolynomial.aeval (0 : Fin r → k)).toRingHom.toAlgebra
      algebraMap_eq := rfl
      relation := MvPolynomial.X
      span_range_relation_eq_ker := (MvPolynomial.ker_aeval_zero k r).symm }
  RingHom.isKoszulRegular_relation_of_isRelativeGlobalCompleteIntersection P
    (P.isRelativeGlobalCompleteIntersection_of_card_eq (by simp))

end Koszul
