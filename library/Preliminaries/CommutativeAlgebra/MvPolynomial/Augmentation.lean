/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/MvPolynomial/Augmentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Different.Formula.SquarePresentation
public import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria
public import Preliminaries.MoreOnAlgebra.TorIndependence
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The augmentation of a polynomial algebra, and the square it presents

Let `k` be a commutative ring and `P = k[x₁, …, x_r]`. Two `P`-algebra structures on two rings
are compared here.

The first is `k` itself, through the augmentation `x_i ↦ 0`. Its kernel is the ideal of the
variables (`MvPolynomial.ker_aeval_zero`), and the variables form a Koszul-regular sequence
(`Koszul.isKoszulRegular_mvPolynomial_X`): they are the relations of a presentation of `k` over
itself with as many relations as variables, hence of a relative global complete intersection, and
Tag 07D2 makes such relations Koszul-regular. Neither statement needs `k` nontrivial or `r`
positive.

The second is a `k`-algebra `R` together with a choice of `f₁, …, f_r ∈ R`, through `x_i ↦ f_i`.
If `T` is a quotient of `R` by exactly the ideal `(f₁, …, f_r)`, then

```
P  --→  R
|       |
k  --→  T
```

commutes (`MvPolynomial.algebraMap_comp_aeval_eq`) and is a pushout of rings, `T = R ⊗_P k`
(`MvPolynomial.isPushout_aeval_augmentation`); and `R` and `k` are Tor independent over `P` as
soon as `f₁, …, f_r` is Koszul-regular in `R`
(`MvPolynomial.torIndependent_aeval_augmentation`). Together these two say that the square
induces a quasi-isomorphism `R ⊗_P^𝐋 k = T`, in the form in which [Stacks, Tag 08QQ] asks for it.

## Main results

* `MvPolynomial.ker_aeval_zero`: the kernel of `k[x₁, …, x_r] → k`, `x_i ↦ 0`, is
  `(x₁, …, x_r)`.
* `Koszul.isKoszulRegular_mvPolynomial_X`: the variables of `k[x₁, …, x_r]` form a
  Koszul-regular sequence, for every commutative ring `k` and every `r`.

## Implementation notes

The two `P`-algebra structures are supplied by `letI` in the statements rather than by instances:
`R` and `k` may well be the same type — the case `k = R`, which is the one the cotangent complex
of a Koszul-regular quotient is computed through — and then no instance can distinguish `x_i ↦ 0`
from `x_i ↦ f_i`. Keeping `k` and `R` as separate variables and letting the caller instantiate
both to one ring is what makes the two structures nameable at once.

`MvPolynomial.torIndependent_aeval_augmentation` has `R` in the first slot and `k` in the
second, which is the order of [Stacks, Tag 08QQ]; the Koszul resolution computes the other
order, so `RingTheory.TorIndependence.TorIndependent.symm` is applied.

`Koszul.isKoszulRegular_mvPolynomial_X` is not subsumed by `MvPolynomial.isKoszulRegular_X` of
`library/Preliminaries/CommutativeAlgebra/MvPolynomial/VariablesRegular.lean`, which proves the
stronger
*regularity* of the sequence but only for `Fin (n + 1)` variables over a nontrivial ring — the
nontriviality being needed for the properness of the ideal they generate, and the positive arity
for the induction-free reading of the predecessor ideals. The route here, through the complete
intersection criterion, is insensitive to both.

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

/-- **The kernel of the augmentation of a polynomial algebra is the ideal of the variables.** A
polynomial is congruent to the constant `p(0)` modulo `(x₁, …, x_r)`, so it lies in the kernel of
`p ↦ p(0)` exactly when it lies in that ideal. -/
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
  refine le_antisymm (fun p hp => ?_) ?_
  · simpa only [show MvPolynomial.aeval (0 : Fin r → k) p = 0 from hp, map_zero, sub_zero]
      using key p
  · rw [hJ, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]

end MvPolynomial

namespace Koszul

/-- **The variables of a polynomial ring form a Koszul-regular sequence**, over any commutative
ring and in any number. They are the relations of the presentation `k = k[x₁, …, x_r]/(x₁, …,
x_r)` of `k` over itself, which has as many relations as variables and whose target is
(trivially) quasi-finite, hence is a relative global complete intersection presentation of
Definition 00SP; the relations of such a presentation are Koszul-regular by [Stacks,
Tag 07D2]. -/
@[sga "6 VII 1.2" "more general"]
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

end
