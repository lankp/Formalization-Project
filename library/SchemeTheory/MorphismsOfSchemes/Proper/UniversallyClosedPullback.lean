/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Proper/UniversallyClosedPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

/-!
# The square of a universally closed morphism

## Main results

* `AlgebraicGeometry.universallyClosed_map_self_pullback`: for a universally closed morphism `X ⟶ Y`
  over `S`, the morphism `X ×_S X ⟶ Y ×_S Y` is universally closed.

## References

* [Stacks Project, Tag 01W0](https://stacks.math.columbia.edu/tag/01W0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- For a universally closed morphism `X ⟶ Y` over `S`, the morphism `X ×_S X ⟶ Y ×_S Y` is
universally closed. -/
lemma universallyClosed_map_self_pullback {S X Y : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S)
    (f : X ⟶ Y) (h : p = f ≫ q) [UniversallyClosed f] :
    UniversallyClosed
      (pullback.map p p q q f f (𝟙 S)
        ((Category.comp_id p).trans h) ((Category.comp_id p).trans h)) :=
  CategoryTheory.MorphismProperty.pullbackMap
    (P := @UniversallyClosed) (f := p) (g := p) (f' := q) (g' := q)
    (i₁ := f) (i₂ := f) inferInstance inferInstance h h

end AlgebraicGeometry
