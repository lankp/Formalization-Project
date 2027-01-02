/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/SiblingFunctors/BoundedCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# The inclusion of a triangulated subcategory into a larger one is exact

## Main results

* `CategoryTheory.ObjectProperty.isTriangulated_ιOfLE`: the inclusion of a triangulated subcategory
  into a larger one is exact.

## References

* [Stacks Project, Tag 0FZZ](https://stacks.math.columbia.edu/tag/0FZZ)
* [Stacks Project, Tag 0FZT](https://stacks.math.columbia.edu/tag/0FZT)
* [Stacks Project, Tag 0FDB](https://stacks.math.columbia.edu/tag/0FDB)
* [Stacks Project, Tag 0FDC](https://stacks.math.columbia.edu/tag/0FDC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {P Q : ObjectProperty C} [P.IsTriangulated] [Q.IsTriangulated]

/-- The inclusion of a triangulated subcategory into a larger one commutes with the shift: it
does so after composition with the fully faithful inclusion of the larger subcategory, where it
becomes the inclusion of the smaller one. -/
noncomputable instance instCommShiftιOfLE (h : P ≤ Q) : (ιOfLE h).CommShift ℤ :=
  Functor.CommShift.ofComp (ιOfLECompιIso h) ℤ

/-- The identification of the inclusion of a triangulated subcategory into a larger one, followed
by the inclusion of that larger one, with the inclusion of the smaller one is compatible with the
shift. -/
instance natTransCommShift_ιOfLECompιIso (h : P ≤ Q) :
    NatTrans.CommShift (ιOfLECompιIso h).hom ℤ :=
  Functor.CommShift.ofComp_compatibility _ _

/-- The inclusion of a triangulated subcategory into a larger one is exact: a triangle of the
smaller subcategory is distinguished exactly when its image in the ambient category is, and that
image is unchanged by the inclusion. -/
instance isTriangulated_ιOfLE (h : P ≤ Q) : (ιOfLE h).IsTriangulated :=
  (Functor.isTriangulated_iff_comp_right (ιOfLECompιIso h)).2 inferInstance

end CategoryTheory.ObjectProperty
