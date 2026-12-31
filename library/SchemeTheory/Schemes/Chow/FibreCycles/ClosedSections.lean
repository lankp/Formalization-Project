/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/FibreCycles/ClosedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.FibreCycles

/-!
# The two integral points of the projective line are closed subschemes

The projective line over a commutative ring is glued from two copies of the affine line along
their common punctured affine line. The origin of either chart therefore misses the other
chart entirely, because the overlap is the locus where the coordinate is invertible. Hence the
closed subscheme `V(X)` of a chart stays closed in the glued scheme, and in particular the
distinguished points `0` and `∞` of `ℙ¹_ℤ` — which are the images of the whole of `Spec ℤ`
under the two chart immersions, the zero section and the infinity section of `ℙ¹_ℤ ⟶ Spec ℤ` —
have closed range.

## Main results

* `DCAG.Chow.range_comp_scheme` and `DCAG.Chow.surjective_of_isIso`: two general facts
  about ranges of morphisms of schemes that the above needs.

## Implementation notes

The overlap inclusion `D.f i j` of the glue datum of Tag 01JE is, for `i ≠ j`, the punctured
chart `Spec k[T, T⁻¹] ⟶ Spec k[X]` precomposed with an `eqToHom` coming from the `dite` that
`CategoryTheory.GlueData.ofGlueData'` inserts; it is extracted here only up to that
precomposition, which is all the range argument needs. The range of the punctured chart is the
basic open set `D(X)`, by the localization description of the range of `Spec` of a localization
map.

Closedness in the glued scheme is checked chart by chart with
`AlgebraicGeometry.Scheme.GlueData.isOpen_iff`, and the two cases are "the chart itself", where
the preimage of the image is the original set because a chart immersion is injective, and "any
other chart", where the preimage is empty by the first result above. The argument never needs
the index type to be `ULift Bool`, so it is stated for an arbitrary pair of distinct indices.

## References

* [Stacks Project, Tag 01JE](https://stacks.math.columbia.edu/tag/01JE)
* [Stacks Project, Tag 02S4](https://stacks.math.columbia.edu/tag/02S4)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Chow

section IntegralSections

/-- The range of a composition of morphisms of schemes is the image of the range. -/
theorem range_comp_scheme {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) :
    Set.range (a ≫ b) = b '' Set.range a := by
  have h : (⇑(a ≫ b) : X → Z) = ⇑b ∘ ⇑a := funext fun x => Scheme.Hom.comp_apply a b x
  rw [h, Set.range_comp]

/-- An isomorphism of schemes is surjective on points. -/
theorem surjective_of_isIso {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] :
    Function.Surjective ⇑g := by
  have : IsIso g.base := inferInstance
  exact (TopCat.homeoOfIso (asIso g.base)).surjective

end IntegralSections

end DCAG.Chow

end
