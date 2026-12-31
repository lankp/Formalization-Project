/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleRestrictionRingSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardEtaleBaseChange

/-!
# The restriction of the structure sheaf along an étale morphism

## Main definitions

* `AlgebraicGeometry.Space.etaleRestrictionRingSheafIso`: the restriction of `𝒪_V` along an étale
  morphism `U ⟶ V` is `𝒪_U`.

## References

* [Stacks Project, Tag 03LV](https://stacks.math.columbia.edu/tag/03LV)
-/

@[expose] public section

open CategoryTheory
open DCAG.Sheaves.ToposPullback CategoryTheory.Sheaf

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U V : AlgebraicSpaces B S hS}

/-- The restriction of `𝒪_V` along an étale morphism `U ⟶ V` is `𝒪_U`. -/
noncomputable def etaleRestrictionRingSheafIso (h : U ⟶ V) (hh : IsEtale B S hS h.hom) :
    pullbackRingSheaf.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS U.1)
        (smallEtaleSetRestriction B S hS h hh) (structureRingSheaf B S hS V) ≅
      structureRingSheaf B S hS U :=
  restrictionRingIso (SmallEtale.topology B S hS U.1) (SmallEtale.topology B S hS V.1)
    (smallEtalePostcomp B S hS h hh) (structureRingSheaf B S hS V)

end AlgebraicGeometry.Space

end
