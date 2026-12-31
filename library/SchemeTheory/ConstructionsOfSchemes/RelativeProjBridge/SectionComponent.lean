/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjBridge/SectionComponent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.SectionRing

/-!
# Homogeneous sections and the grading of the ring of sections

Let `A` be a quasi-coherent graded `𝒪_S`-algebra and `U` an open of `S`. The homogeneous sections of
degree `n` are the elements of degree `n` of the graded ring of sections over `U`, linearly over
`Γ(S, U)`.

## Main definitions

* `ofGrading`: the inclusion of the homogeneous sections of degree `n` into the part of degree `n`
  of the ring of sections.
* `gradeZeroHom`: the homomorphism `Γ(S, U) →+* A_0(U)` to the part of degree zero of the ring of
  sections.

## Main results

* `coe_ofGrading_smul`: the image of `r • y` in the ring of sections is the product of the images of
  `y` and `r`.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace SheafGradedAlgebra

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (U : S.Opens)

/-! ### The two presentations of a homogeneous degree -/

/-- The inclusion of the homogeneous sections of degree `n` into the part of degree `n` of the ring
of sections. -/
noncomputable def ofGrading (n : ℕ) : A.sectionPieces U n →+ A.grading U n :=
  (DirectSum.of (A.sectionPieces U) n).rangeRestrict

/-- The image of a homogeneous section in the ring of sections is its image under `DirectSum.of`. -/
@[simp]
theorem coe_ofGrading {n : ℕ} (y : A.sectionPieces U n) :
    ((A.ofGrading U n y : A.grading U n) : A.sectionRing U)
      = DirectSum.of (A.sectionPieces U) n y := rfl

/-- An element of degree `n` of the ring of sections is the image of its component of degree `n`. -/
theorem of_component {n : ℕ} (a : A.grading U n) :
    DirectSum.of (A.sectionPieces U) n ((a : A.sectionRing U) n) = (a : A.sectionRing U) := by
  obtain ⟨y, hy⟩ := a.2
  rw [← hy, DirectSum.of_eq_same]

/-! ### The degree-zero scalars -/

/-- The homomorphism `Γ(S, U) →+* A_0(U)` to the part of degree zero of the ring of sections. -/
noncomputable def gradeZeroHom : Γ(S, U) →+* A.grading U 0 where
  toFun r := ⟨A.strHom U r, A.strHom_mem U r⟩
  map_one' := Subtype.ext (map_one (A.strHom U))
  map_mul' r s := Subtype.ext (map_mul (A.strHom U) r s)
  map_zero' := Subtype.ext (map_zero (A.strHom U))
  map_add' r s := Subtype.ext (map_add (A.strHom U) r s)

/-- The image of `gradeZeroHom U r` in the section ring is `strHom U r`. -/
@[simp]
theorem coe_gradeZeroHom (r : Γ(S, U)) :
    ((A.gradeZeroHom U r : A.grading U 0) : A.sectionRing U) = A.strHom U r := rfl

/-- The image of `r • y` in the ring of sections is the product of the images of `y` and `r`. -/
theorem coe_ofGrading_smul {n : ℕ} (r : Γ(S, U)) (y : A.sectionPieces U n) :
    ((A.ofGrading U n (r • y) : A.grading U n) : A.sectionRing U)
      = ((A.ofGrading U n y : A.grading U n) : A.sectionRing U)
        * ((A.gradeZeroHom U r : A.grading U 0) : A.sectionRing U) :=
  (A.strHom_mul_of U r y).symm.trans (_root_.mul_comm _ _)

end SheafGradedAlgebra

end DCAG.AlgebraicGeometry.RelativeProjBridge

end
