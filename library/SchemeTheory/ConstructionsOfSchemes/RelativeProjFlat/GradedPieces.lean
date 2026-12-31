/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjFlat/GradedPieces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Colimit.Ring
public import Preliminaries.CommutativeAlgebra.Flat.DirectLimit
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.AwayDirectLimit
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.AwayFlatOverBase
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.SectionRing

/-!
# The ring of sections of a graded algebra as an algebra over the base

Let `A` be a quasi-coherent graded `𝒪_S`-algebra and `U` an open of `S`. The graded ring of sections
`A(U)` is an algebra over `Γ(S, U)`, through its degree-zero part.

## Main results

* `toGradeZero_eq`: the homomorphism from `Γ(S, U)` to the degree-zero part is the structure
  homomorphism followed by the projection to degree zero.

## References

* [Stacks Project, Tag 0D4C](https://stacks.math.columbia.edu/tag/0D4C)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01U4](https://stacks.math.columbia.edu/tag/01U4)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra

open DCAG.AlgebraicGeometry.RelativeProjBridge

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (U : S.Opens)

/-- The `Γ(S, U)`-algebra structure on the graded ring of sections over `U`. -/
@[instance_reducible]
def sectionRingAlgebra : Algebra Γ(S, U) (A.sectionRing U) :=
  (A.strHom U).toAlgebra

include A in
/-- The homomorphism from `Γ(S, U)` to the degree-zero part is the structure homomorphism followed
by the projection to degree zero. -/
theorem toGradeZero_eq :
    letI := A.sectionRingAlgebra U
    GradedRing.toGradeZero (A.grading U) (A.strHom_mem U) =
      (GradedRing.projZeroRingHom' (A.grading U)).comp (A.strHom U) :=
  let := A.sectionRingAlgebra U
  RingHom.ext fun r ↦
    (GradedRing.projZeroRingHom'_apply_coe _ ⟨_, A.strHom_mem U r⟩).symm

end DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra

end
