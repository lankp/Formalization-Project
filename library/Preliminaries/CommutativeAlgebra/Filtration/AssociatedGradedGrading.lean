/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Filtration/AssociatedGradedGrading.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Preliminaries.CommutativeAlgebra.DirectSum.ExternalGrading
public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGraded

/-!
# The grading of the associated graded ring

Let `Gr_I(A) = ⨁ Iⁿ/Iⁿ⁺¹`. Its part of degree `0` is `A/I`, and `Gr_I(A) = 0` if and only if
`I = A`.

## Main definitions

* `AssociatedGraded.grading`: the grading of `Gr_I(A)` by additive subgroups, as Mathlib's
  `GradedRing` needs it.
* `AssociatedGraded.gradeZeroMk`: the class in degree `0` of an element of `A`.

## Implementation notes

`grading` is an `abbrev`, so that instance search finds `DCAG.ExternalGrading.gradedRing`.
`instAddSubgroupClassGradedRing` repeats Mathlib's instance for this ring with higher priority,
since instance search does not find it when many modules are imported.

## References

* [Stacks Project, Section 51.22 (0GA6)](https://stacks.math.columbia.edu/tag/0GA6) — where
  `Gr_I(A)` is formed and its `Proj` is taken over `Spec` of its degree-zero part.
* [Stacks Project, Section 15.4 (07VD)](https://stacks.math.columbia.edu/tag/07VD) — the
  associated graded ring itself.
-/

@[expose] public noncomputable section

namespace AssociatedGraded

open DirectSum

universe u

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- The grading of `Gr_I(A) = ⨁ Iⁿ/Iⁿ⁺¹` by the images of the summands. -/
abbrev grading : ℕ → AddSubgroup (gradedRing I) :=
  DCAG.ExternalGrading.summand (fun n ↦ piece (M := A) I n)

/-- `AddSubgroup (Gr_I(A))` is a class of additive subgroups of `Gr_I(A)`. See the implementation
notes. -/
instance (priority := 10000) instAddSubgroupClassGradedRing :
    AddSubgroupClass (AddSubgroup (gradedRing I)) (gradedRing I) :=
  AddSubgroup.instAddSubgroupClass

/-- The image of an element of `Iⁿ/Iⁿ⁺¹` under the `n`-th structure map lies in the degree-`n`
piece of the grading. -/
theorem of_mem_grading {n : ℕ} (a : piece (M := A) I n) :
    DirectSum.of (fun k ↦ piece (M := A) I k) n a ∈ grading I n :=
  DCAG.ExternalGrading.of_mem_summand n a

/-- The class in degree `0` of an element of `A`. Every element of `A` lies in `I⁰ = A`, so this
is defined without hypothesis. -/
def gradeZeroMk (a : A) : piece (M := A) I 0 := mk I 0 ⟨a, by simp [power]⟩

/-- The class of `a` in degree `0` vanishes exactly when `a ∈ I`. -/
theorem gradeZeroMk_eq_zero_iff (a : A) : gradeZeroMk I a = 0 ↔ a ∈ I := by
  rw [gradeZeroMk, mk, Submodule.Quotient.mk_eq_zero]
  simp

end AssociatedGraded
