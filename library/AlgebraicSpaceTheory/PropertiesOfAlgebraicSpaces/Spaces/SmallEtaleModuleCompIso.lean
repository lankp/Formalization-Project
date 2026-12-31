/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModuleCompIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import Mathlib.CategoryTheory.Adjunction.Additive
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp
public import Preliminaries.ModulesOnSites.Sheaf.PullbackModuleNatIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback

/-!
# The composite of two morphisms of small étale ringed topoi

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleRingedToposHomComp`: the composite of the morphisms of small
  étale ringed topoi of `f : X ⟶ Y` and `g : Y ⟶ Z`.

## Implementation notes

The composite has a name of its own, since the implicit ringed topoi of
`AlgebraicGeometry.RingedToposHom.comp` are expensive to infer.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS}

/-- The composite of the morphisms of small étale ringed topoi of `f : X ⟶ Y` and `g : Y ⟶ Z`. -/
noncomputable abbrev smallEtaleRingedToposHomComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    RingedToposHom (smallEtaleRingedTopos B S hS X) (smallEtaleRingedTopos B S hS Z) :=
  RingedToposHom.comp (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (Z := smallEtaleRingedTopos B S hS Z)
    (smallEtaleRingedToposHom B S hS g) (smallEtaleRingedToposHom B S hS f)

end AlgebraicGeometry.Space

end
