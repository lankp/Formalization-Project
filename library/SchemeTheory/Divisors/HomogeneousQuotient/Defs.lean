/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HomogeneousQuotient/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Preliminaries.CommutativeAlgebra.DirectSum.GradedSubmodule

/-!
# The internal grading on a quotient by a homogeneous ideal

Let `A` be a commutative `R`-algebra with an internal grading `𝒜 : ι → Submodule R A`, and let `I`
be a homogeneous ideal of `A`. The images of the `𝒜 i` in `A ⧸ I` make the quotient a graded ring.

## Main definitions

* `DCAG.RingTheory.HomogeneousQuotient.quotientGrading`: the grading induced on `A ⧸ I` by a grading
  `𝒜` of `A` and a homogeneous ideal `I`: the degree-`i` piece is the image of `𝒜 i` under the
  quotient map

## Main results

* `DCAG.RingTheory.HomogeneousQuotient.mem_quotientGrading_iff`: an element of `A ⧸ I` has degree
  `i` exactly when it is the class of an element of `𝒜 i`
* `DCAG.RingTheory.HomogeneousQuotient.quotientGrading.decomposition`: the quotient of a graded ring
  by a homogeneous ideal is the direct sum of the images of the graded pieces
* `DCAG.RingTheory.HomogeneousQuotient.quotientGrading.gradedRing`: the quotient of a graded ring by
  a homogeneous ideal is a graded ring

## References

* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
* [Stacks Project, Tag 0BXL](https://stacks.math.columbia.edu/tag/0BXL)
-/

@[expose] public section

open DirectSum

universe u v w

namespace DCAG.RingTheory.HomogeneousQuotient

variable {ι : Type v} {R : Type u} {A : Type w} [DecidableEq ι] [AddMonoid ι]
  [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]
  (I : HomogeneousIdeal 𝒜)

/-- A homogeneous ideal is homogeneous as an `R`-submodule: every graded component of a member
is again a member. -/
theorem restrictScalars_isHomogeneous (i : ι) (a : A)
    (ha : a ∈ I.toIdeal.restrictScalars R) :
    (DirectSum.decompose 𝒜 a i : A) ∈ I.toIdeal.restrictScalars R :=
  I.is_homogeneous' i ha

/-- The grading induced on `A ⧸ I` by a grading `𝒜` of `A` and a homogeneous ideal `I`: the
degree-`i` piece is the image of `𝒜 i` under the quotient map. -/
def quotientGrading (i : ι) : Submodule R (A ⧸ I.toIdeal) :=
  Submodule.quotientGrading 𝒜 (I.toIdeal.restrictScalars R) i

/-- An element of `A ⧸ I` has degree `i` exactly when it is the class of an element of `𝒜 i`. -/
theorem mem_quotientGrading_iff {i : ι} {x : A ⧸ I.toIdeal} :
    x ∈ quotientGrading 𝒜 I i ↔ ∃ a ∈ 𝒜 i, Ideal.Quotient.mk I.toIdeal a = x :=
  Iff.rfl

/-- The class of a degree-`i` element of `A` has degree `i` in `A ⧸ I`. -/
theorem quotientGrading_mk_mem {i : ι} {a : A} (ha : a ∈ 𝒜 i) :
    Ideal.Quotient.mk I.toIdeal a ∈ quotientGrading 𝒜 I i :=
  (mem_quotientGrading_iff 𝒜 I).2 ⟨a, ha, rfl⟩

/-- The quotient of a graded ring by a homogeneous ideal is the direct sum of the images of the
graded pieces. -/
noncomputable instance quotientGrading.decomposition :
    DirectSum.Decomposition (quotientGrading 𝒜 I) :=
  Submodule.quotientGrading.decomposition 𝒜 (I.toIdeal.restrictScalars R)
    (restrictScalars_isHomogeneous 𝒜 I)

/-- The quotient of a graded ring by a homogeneous ideal is a graded ring. -/
noncomputable instance quotientGrading.gradedRing : GradedRing (quotientGrading 𝒜 I) where
  one_mem := by simpa using quotientGrading_mk_mem 𝒜 I (SetLike.one_mem_graded 𝒜)
  mul_mem := by
    intro i j x y hx hy
    obtain ⟨a, ha, rfl⟩ := (mem_quotientGrading_iff 𝒜 I).1 hx
    obtain ⟨b, hb, rfl⟩ := (mem_quotientGrading_iff 𝒜 I).1 hy
    rw [← map_mul]
    exact quotientGrading_mk_mem 𝒜 I (SetLike.mul_mem_graded ha hb)

end DCAG.RingTheory.HomogeneousQuotient

end
