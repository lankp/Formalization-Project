/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpacesEtaleStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleComparison
public import Mathlib.CategoryTheory.Limits.Final.Type
public import Preliminaries.Tags.StacksAttribute

/-!
# Stalks of presheaves on the spaces-étale site

Let `x` be a geometric point of an algebraic space `X` over `S`. The stalk at `x` of a
presheaf on the *small* étale site of `X` is the colimit of its sections over the small étale
neighbourhoods of `x` (Stacks 04JY). A presheaf on the *spaces*-étale site of `X` has a
larger diagram available: its sections over all étale neighbourhoods of `x`, in the sense of
Stacks 04JV, where the neighbourhood may be any algebraic space étale over `X`. The two
colimits agree, because the small étale neighbourhoods are initial among all of them.

## Main definitions

* `AlgebraicGeometry.Space.spacesNeighborhoodFunctor` reads an étale neighbourhood of `x` as
  an object of the spaces-étale site of `X`.
* `AlgebraicGeometry.Space.spacesNeighborhoodSections` is the diagram of sections of a
  presheaf on the spaces-étale site over the étale neighbourhoods of `x`, and
  `AlgebraicGeometry.Space.spacesStalkSet` is its set-valued colimit;
  `AlgebraicGeometry.Space.spacesStalkSetFunctor` makes that colimit functorial.

## Implementation notes

The identification is stated as a natural isomorphism of set-valued functors on presheaves,
which keeps its compatibility with maps of sheaves and needs no sheaf condition: it holds
already for presheaves on the spaces-étale site, and restriction along the comparison functor
turns a sheaf on the spaces-étale site into one on the small étale site.

Everything rests on one definitional coincidence: composing
`AlgebraicGeometry.Space.EtaleNeighborhood.ofSmallEtale`, which reads a small étale
neighbourhood as an étale neighbourhood, with
`AlgebraicGeometry.Space.spacesNeighborhoodFunctor` gives literally the comparison functor of
Stacks 03G1 applied to the underlying chart — both are the Yoneda algebraic space of the
chart with the chart as its structure morphism. So the two diagrams of sections are the same
functor, and the comparison of the colimits is
`CategoryTheory.Functor.colimitTypePrecomp` along
`AlgebraicGeometry.Space.EtaleNeighborhood.ofSmallEtale`, bijective because that functor is
initial.

## References

* [Stacks Project, Tag 04JZ](https://stacks.math.columbia.edu/tag/04JZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u w

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} (x : GeometricPoint B S hS X.1)

/-- A morphism of étale neighbourhoods of `x`, read as a morphism of the spaces-étale site of
`X` between the objects underlying its source and target. -/
def spacesNeighborhoodMap {U V : EtaleNeighborhood B S hS X.1 X.2 x} (f : U ⟶ V) :
    etaleSiteObjectOfNeighborhood B S hS X x U ⟶
      etaleSiteObjectOfNeighborhood B S hS X x V :=
  ObjectProperty.homMk (Over.homMk (ObjectProperty.homMk f.hom)
    (ObjectProperty.hom_ext _ f.over))

end AlgebraicGeometry.Space

end
