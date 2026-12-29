/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/DerivedCategory/HomotopyCategoryShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Quotient.Preadditive
public import Mathlib.CategoryTheory.Shift.Quotient
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DifferentialGradedAlgebra.Module.HasShift
public import Preliminaries.DifferentialGradedAlgebra.HomotopyCategoryShift

/-!
# The shift comparisons of the homotopy category of differential graded modules

For a differential graded algebra `(A, d)` over a commutative ring `R`, the homotopy category
`K(A, d)` of right differential graded `A`-modules is additive and carries the shift induced by
the shift `M ↦ M[k]` of differential graded modules. That structure is built in
`DCAG.Ch22.HomotopyCategoryShift`; this file records the *computations* of the resulting
comparison isomorphisms, in the spelling the pretriangulated structure consumes: the shift on
`K(A, d)` is the one `CategoryTheory.Quotient` induces from the shift downstairs, so the
quotient functor commutes with the shift on the nose and every component of its
`CategoryTheory.Functor.commShiftIso` is an `eqToHom`.

Those identities are what makes the pretriangulated structure of `K(A, d)` computable: a triangle
written with the comparison of `CategoryTheory.Quotient.functor_obj_shift` and one written with
`CategoryTheory.Functor.commShiftIso` are then the same triangle.

## Main results

* `DifferentialGradedModule.toHomotopyCategory_obj_shift`: the quotient functor commutes with the
  shift on objects on the nose.
* `DifferentialGradedModule.toHomotopyCategory_commShiftIso_hom_app` and
  `DifferentialGradedModule.toHomotopyCategory_commShiftIso_inv_app`: every component of the
  commutation isomorphism of the quotient functor with the shift is an `eqToHom`.

## Implementation notes

The preadditive structure of `K(A, d)`, its zero object, the additivity of the quotient functor
and of the shift functors, and the shift itself all come from
`DCAG.Ch22.HomotopyCategoryShift`; nothing of that is repeated here.

The shift on the homotopy category is `CategoryTheory.HasShift.quotient`, obtained from
`DifferentialGradedModule.homotopyRelCompatibleWithShift`. Its objects and morphisms are those of
the shift of differential graded modules, but only after unfolding that construction, which the
elaborator does not do at default transparency; the identities below are therefore proved with
`with_unfolding_all rfl` and then used as rewrite rules, so that no later proof has to unfold
anything. The two statements about `shiftFunctorCompIsoId` are instead derived from
`CategoryTheory.Functor.map_shiftFunctorCompIsoId_hom_app` together with the computation of
`commShiftIso`, which keeps them cheap.

## References

* [Stacks Project, Tag 09JQ](https://stacks.math.columbia.edu/tag/09JQ)
* [Stacks Project, Tag 09K6](https://stacks.math.columbia.edu/tag/09K6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ZeroObject

namespace DifferentialGradedModule

universe u

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra R)

/-- The quotient functor to the homotopy category commutes with the shift on objects on the
nose. -/
theorem toHomotopyCategory_obj_shift (X : DifferentialGradedModule A) (n : ℤ) :
    (CategoryTheory.shiftFunctor (HomotopyCategory A) n).obj ((toHomotopyCategory A).obj X) =
      (toHomotopyCategory A).obj
        ((CategoryTheory.shiftFunctor (DifferentialGradedModule A) n).obj X) := by
  with_unfolding_all rfl

/-- Every component of the isomorphism expressing that the quotient functor commutes with the
shift is an `eqToHom`. -/
theorem toHomotopyCategory_commShiftIso_hom_app (X : DifferentialGradedModule A) (n : ℤ) :
    ((toHomotopyCategory A).commShiftIso n).hom.app X =
      eqToHom (toHomotopyCategory_obj_shift A X n).symm := by
  with_unfolding_all rfl

end DifferentialGradedModule
