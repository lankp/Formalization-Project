/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Filtration/AssociatedGradedGrading.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.CommutativeAlgebra.DirectSum.ExternalGrading
public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGraded

/-!
# The internal grading of the associated graded ring, and its degree-zero part

`AssociatedGraded.gradedRing I` is the associated graded ring `Gr_I(A) = ⨁_{n ≥ 0} Iⁿ/Iⁿ⁺¹` of an
ideal `I` of a commutative ring `A`, built as an *external* direct sum carrying a
`DirectSum.GCommRing` structure. Every statement about a graded ring that mentions homogeneous
ideals — `Ideal.IsHomogeneous`, `HomogeneousIdeal.irrelevant`, `ProjectiveSpectrum`, and so
`AlgebraicGeometry.Proj` — is instead stated for Mathlib's *internal* picture `GradedRing 𝒜`,
for a family `𝒜` of additive subgroups decomposing the ring.

This file supplies the internal grading, as the images of the structure maps
(`DCAG.ExternalGrading.summand`), and identifies its degree-zero part: the canonical ring map
`A → (Gr_I(A))₀` is surjective with kernel `I`, so `(Gr_I(A))₀ = A/I`. It also records when
`Gr_I(A)` is the zero ring, which is exactly when `I = A`.

The degree-zero identification is what makes the structure morphism
`AlgebraicGeometry.Proj.toSpecZero` of `Proj (Gr_I(A))` a morphism to `Spec(A/I)`, which is the
form in which it appears in [Stacks, Tag 0GA6].

## Main definitions

* `AssociatedGraded.grading`: the internal grading of `Gr_I(A)`, as a family
  `ℕ → AddSubgroup (Gr_I(A))`. The `GradedRing` instance for it is
  `DCAG.ExternalGrading.gradedRing`.
* `AssociatedGraded.gradeZeroMk`: the class in degree `0` of an element of `A`.

## Implementation notes

`grading` is an `abbrev` rather than a `def` so that instance search unfolds it and finds
`DCAG.ExternalGrading.gradedRing`; with a `def` the `GradedRing` instance has to be supplied as
a term at every use.

`instAddSubgroupClassGradedRing` repeats Mathlib's `AddSubgroup.instAddSubgroupClass` at this one
ring, at raised priority. It is not redundant: once the ambient import set is large, instance
search no longer finds `AddSubgroupClass (AddSubgroup (Gr_I(A))) (Gr_I(A))` on its own, while
`AddSubmonoidClass` is still found — so `GradedRing (grading I)` and `Proj (grading I)` elaborate
but `SetLike.GradeZero.instCommRing`, `integerGrading` and the twisting sheaves do not. Supplying
it here makes the degree-zero ring structure, and everything downstream of it, available to any
module importing this one.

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

/-- **The internal grading of the associated graded ring `Gr_I(A) = ⨁_{n ≥ 0} Iⁿ/Iⁿ⁺¹`**: the
degree-`n` piece is the image of the `n`-th structure map of the direct sum. The `GradedRing`
instance is `DCAG.ExternalGrading.gradedRing`, which applies because
`AssociatedGraded.gradedCommRing` makes the family of pieces a `DirectSum.GCommRing`. -/
abbrev grading : ℕ → AddSubgroup (gradedRing I) :=
  DCAG.ExternalGrading.summand (fun n => piece (M := A) I n)

/-- `AddSubgroup (Gr_I(A))` is a class of additive subgroups of `Gr_I(A)`. See the implementation
notes: this is Mathlib's instance, restated at raised priority because instance search stops
finding it once the ambient import set is large. -/
instance (priority := 10000) instAddSubgroupClassGradedRing :
    AddSubgroupClass (AddSubgroup (gradedRing I)) (gradedRing I) :=
  AddSubgroup.instAddSubgroupClass

/-- The image of an element of `Iⁿ/Iⁿ⁺¹` under the `n`-th structure map lies in the degree-`n`
piece of the grading. -/
theorem of_mem_grading {n : ℕ} (a : piece (M := A) I n) :
    DirectSum.of (fun k => piece (M := A) I k) n a ∈ grading I n :=
  DCAG.ExternalGrading.of_mem_summand n a

/-- The class in degree `0` of an element of `A`. Every element of `A` lies in `I⁰ = A`, so this
is defined without hypothesis. -/
def gradeZeroMk (a : A) : piece (M := A) I 0 := mk I 0 ⟨a, by simp [power]⟩

/-- The class of `a` in degree `0` vanishes exactly when `a ∈ I`. -/
theorem gradeZeroMk_eq_zero_iff (a : A) : gradeZeroMk I a = 0 ↔ a ∈ I := by
  rw [gradeZeroMk, mk, Submodule.Quotient.mk_eq_zero]
  simp

end AssociatedGraded

end
