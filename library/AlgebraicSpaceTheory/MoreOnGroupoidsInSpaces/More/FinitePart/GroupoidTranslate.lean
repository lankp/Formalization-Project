/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/More/FinitePart/GroupoidTranslate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Data.Set.Finite.Range
public import Preliminaries.Categories.GroupoidInFunctors.Basic
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.BaseChangeSquare
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.AlgebraicSpace
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.FppfSheaf
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.WithSection
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.PointwiseComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.SeparatedClosed
public import Mathlib.CategoryTheory.Elements

/-!
# The base change of an ambient fibre product and its second projection

For morphisms `h : T' ⟶ T` and `a : T ⟶ Y`, the canonical morphism `T' ×_Y X ⟶ T ×_Y X` commutes
with the projections to `X`: `AlgebraicGeometry.Space.baseChangeAmbientMap_comp_snd`. It is used to
compare open subspaces of the arrows of a groupoid after base change ([Stacks, Tag 04RT]).

## References

* [Stacks Project, Tag 04PC](https://stacks.math.columbia.edu/tag/04PC)
* [Stacks Project, Tag 04PE](https://stacks.math.columbia.edu/tag/04PE)
* [Stacks Project, Tag 04RS](https://stacks.math.columbia.edu/tag/04RS)
* [Stacks Project, Tag 04RT](https://stacks.math.columbia.edu/tag/04RT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u w

namespace AlgebraicGeometry.Space

/-- The base-change morphism of ambient fibre products is the identity on the `X` component. -/
theorem baseChangeAmbientMap_comp_snd (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y T T' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (a : T ⟶ Y) (h : T' ⟶ T) :
    baseChangeAmbientMap B S hS f a h ≫ pullback.snd a.hom f.hom =
      pullback.snd (h ≫ a).hom f.hom := by
  dsimp [baseChangeAmbientMap]
  rw [pullback.lift_snd]
  exact Category.comp_id _

end AlgebraicGeometry.Space

end
