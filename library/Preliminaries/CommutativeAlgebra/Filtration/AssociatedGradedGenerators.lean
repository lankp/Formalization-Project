/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Filtration/AssociatedGradedGenerators.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGraded

/-!
# Generators of a Noetherian graded module over an associated graded ring

Let `I` be an ideal of `A` and `⨁ₙ Bₙ` a Noetherian graded module over `⨁ₙ Iⁿ/Iⁿ⁺¹`. For every
graded submodule `E` there is a finite set of elements of degree `1` of the ring by which `Eₙ`
generates `Eₙ₊₁` for all large `n`. The ideal `I` need not be finitely generated.

## Main definitions

* `AssociatedGraded.classOfPow`: the class in degree `n` of an element of `Iⁿ`.
* `AssociatedGraded.homogeneousPart`: the part of degree `n` of an element of a direct sum, as an
  element of the sum.

## Implementation notes

A graded submodule is a family of additive subgroups `P n ⊆ Bₙ` that is closed under the action
(`homogeneousSubmodule`).

## References

* [Stacks Project, Tag 0GYS](https://stacks.math.columbia.edu/tag/0GYS)
-/

@[expose] public section

open scoped DirectSum

universe u v

namespace AssociatedGraded

variable {A : Type u} [CommRing A]

/-- The class in degree `n` of an element of `Iⁿ`, as an element of the associated graded
ring `⨁ₖ Iᵏ/Iᵏ⁺¹`. -/
def classOfPow (I : Ideal A) (n : ℕ) : ↥(I ^ n) →+ gradedRing I where
  toFun a := DirectSum.of (fun j ↦ piece (M := A) I j) n
    (mk I n ⟨a.1, by simpa only [ring_power_eq] using a.2⟩)
  map_zero' := by
    change DirectSum.of _ n (0 : piece (M := A) I n) = 0
    exact map_zero _
  map_add' a b := by
    exact map_add (DirectSum.of (fun j ↦ piece (M := A) I j) n) (mk I n ⟨a.1, _⟩) (mk I n ⟨b.1, _⟩)

/-- Multiplying the classes of `a ∈ Iⁱ` and `b ∈ Iʲ` gives the class of `a * b` in degree
`i + j`. -/
theorem classOfPow_mul (I : Ideal A) (i j : ℕ) (a : ↥(I ^ i)) (b : ↥(I ^ j)) :
    classOfPow I (i + j) ⟨a.1 * b.1, by simpa only [pow_add] using Ideal.mul_mem_mul a.2 b.2⟩ =
      classOfPow I i a * classOfPow I j b := by
  dsimp [classOfPow]
  simp [of_mul_of, homogeneousSMul_mk]

/-- The degree-`n` homogeneous part of an element of a direct sum, viewed again as an element of
the direct sum. -/
def homogeneousPart (B : ℕ → Type v) [∀ n, AddCommGroup (B n)] (n : ℕ) :
    (⨁ j, B j) →+ (⨁ j, B j) :=
  (DirectSum.of B n).comp (DFinsupp.evalAddMonoidHom n)

/-- The degree-`n` homogeneous part of a homogeneous element of degree `j` is the element itself
when `j = n`, and zero otherwise. -/
theorem homogeneousPart_of (B : ℕ → Type v) [∀ n, AddCommGroup (B n)] (n j : ℕ) (x : B j) :
    homogeneousPart B n (DirectSum.of B j x) =
      if j = n then DirectSum.of B j x else 0 := by
  by_cases h : j = n
  · subst j
    change DirectSum.of B n ((DirectSum.of B n x) n) = _
    simp
  · change DirectSum.of B n ((DirectSum.of B j x) n) = _
    simp [DirectSum.of_apply, h]

end AssociatedGraded
