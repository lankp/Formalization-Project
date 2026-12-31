/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleInverseImageStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionAdjunction

/-!
# The inverse image along an étale morphism is restriction

## Main definitions

* `AlgebraicGeometry.Space.smallToposMorphismTypeUInverseImageIso`: the inverse image of sheaves of
  sets along an étale morphism is restriction.

## References

* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U V : AlgebraicSpaces B S hS}

/-- The inverse image of sheaves of sets along an étale morphism is restriction. -/
noncomputable def smallToposMorphismTypeUInverseImageIso (h : U ⟶ V)
    (hh : IsEtale B S hS h.hom) :
    (smallToposMorphismTypeU B S hS h).inverseImage ≅ smallEtaleSetRestriction B S hS h hh :=
  (smallToposMorphismTypeU B S hS h).adj.leftAdjointUniq
    (smallEtaleSetRestrictionAdjunction B S hS h hh)

end AlgebraicGeometry.Space

end
