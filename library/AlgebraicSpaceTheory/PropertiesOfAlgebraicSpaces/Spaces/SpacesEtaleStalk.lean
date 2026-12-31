/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpacesEtaleStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleNeighborhood
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# Étale neighbourhoods in the site of étale spaces

## Main definitions

* `AlgebraicGeometry.Space.spacesNeighborhoodMap`: a morphism of étale neighbourhoods, as a morphism
  of étale spaces over `X`.

## References

* [Stacks Project, Tag 04JZ](https://stacks.math.columbia.edu/tag/04JZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u w

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} (x : GeometricPoint B S hS X.1)

/-- A morphism of étale neighbourhoods, as a morphism of étale spaces over `X`. -/
def spacesNeighborhoodMap {U V : EtaleNeighborhood B S hS X.1 X.2 x} (f : U ⟶ V) :
    etaleSiteObjectOfNeighborhood B S hS X x U ⟶
      etaleSiteObjectOfNeighborhood B S hS X x V :=
  ObjectProperty.homMk (Over.homMk (ObjectProperty.homMk f.hom)
    (ObjectProperty.hom_ext _ f.over))

end AlgebraicGeometry.Space

end
