/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/RingedToposSmallModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Sites.InducedTopology

/-!
# A small model of a ringed topos

Let `(C, J)` be a `w`-essentially small site with a sheaf of commutative rings in `Type w`.

## Main definitions

* `AlgebraicGeometry.RingedTopos.smallModelTopology`: the topology on the small model of `C` that is
  induced by `J`.
* `AlgebraicGeometry.RingedTopos.smallModelStructureSheaf`: the restriction of the sheaf of rings to
  the small model.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 00XU](https://stacks.math.columbia.edu/tag/00XU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u v' u'

namespace AlgebraicGeometry.RingedTopos

section Site

variable {C : Type u} [Category.{v} C] [EssentiallySmall.{w} C]

/-- A category with limits has the limits that compute right Kan extensions along the equivalence
from the small model. -/
instance hasLimitsOfShape_structuredArrow_equivSmallModel_inverse_op (W : Cᵒᵖ)
    (A : Type u') [Category.{w} A] [HasLimits A] :
    HasLimitsOfShape (StructuredArrow W (equivSmallModel.{w} C).inverse.op) A :=
  have : EssentiallySmall.{w}
      (StructuredArrow W (equivSmallModel.{w} C).inverse.op) := inferInstance
  hasLimitsOfShape_of_essentiallySmall _ _

/-- A category with limits has the limits that compute right Kan extensions along the equivalence to
the small model. -/
instance hasLimitsOfShape_structuredArrow_equivSmallModel_functor_op
    (W : (SmallModel.{w} C)ᵒᵖ) (A : Type u') [Category.{w} A] [HasLimits A] :
    HasLimitsOfShape (StructuredArrow W (equivSmallModel.{w} C).functor.op) A :=
  have : EssentiallySmall.{w}
      (StructuredArrow W (equivSmallModel.{w} C).functor.op) := inferInstance
  hasLimitsOfShape_of_essentiallySmall _ _

/-- The topology on the small model that is induced by `J`. -/
noncomputable abbrev smallModelTopology (J : GrothendieckTopology C) :
    GrothendieckTopology (SmallModel.{w} C) :=
  (equivSmallModel.{w} C).inverse.inducedTopology J

end Site

section Model

variable {C : Type u} [Category.{v} C] [EssentiallySmall.{w} C]
  (J : GrothendieckTopology C) (O : Sheaf J CommRingCat.{w})

/-- The restriction of a sheaf of commutative rings to the small model. -/
noncomputable abbrev smallModelStructureSheaf :
    Sheaf (smallModelTopology.{w} J) CommRingCat.{w} :=
  ((equivSmallModel.{w} C).inverse.sheafPushforwardContinuous CommRingCat.{w}
    (smallModelTopology.{w} J) J).obj O

end Model

end AlgebraicGeometry.RingedTopos

end
