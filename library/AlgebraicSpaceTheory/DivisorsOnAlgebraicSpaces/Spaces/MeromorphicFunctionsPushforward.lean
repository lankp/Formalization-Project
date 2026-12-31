/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/MeromorphicFunctionsPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous

/-!
# The base change of an étale chart along a representable morphism of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.baseChangeChartDiagram` is the commutative square of étale charts formed
  by a chart of `Y` and its base change along a representable morphism `X ⟶ Y`.

## References

* [Stacks Project, Tag 0EN8](https://stacks.math.columbia.edu/tag/0EN8)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hr : yoneda.relativelyRepresentable f.hom)

/-- The commutative square of étale charts formed by a chart `V` of `Y` and its base change
`V ×_Y X` along a representable morphism `X ⟶ Y`. -/
noncomputable def baseChangeChartDiagram (V : SmallEtale B S hS Y.1) :
    ChartDiagram B S hS X.1 Y.1 f.hom where
  U := (smallBaseChange B S hS f hr).obj V
  V := V
  g := hr.snd V.1.hom
  comm := hr.w V.1.hom

end AlgebraicGeometry.Space

end
