/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CanonicalSectionRegular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisor

/-!
# Morphisms out of a sheafification of modules on an algebraic space

## Main results

* `AlgebraicGeometry.Space.hom_ext_of_toSheafify`: a morphism from the sheafification of a presheaf
  of `𝒪_X`-modules to an `𝒪_X`-module is determined by its restriction to the presheaf.

## References

* [Stacks Project, Tag 0847](https://stacks.math.columbia.edu/tag/0847)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite
open DCAG.SheafOfModules.Invertible

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- A morphism of `𝒪_X`-modules out of a sheafification is determined by its composite with the unit
of sheafification. -/
theorem hom_ext_of_toSheafify {P : PresheafOfModules.{u}
    (DCAG.ringPresheaf (structureCommRings B S hS X))}
    {N : SheafOfModules.{u} (structureRingSheaf B S hS X)}
    {p q : (structureSheafification (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property).obj P ⟶ N}
    (h : (structureSheafificationAdjunction (structureCommRings B S hS X)
          (structureRingSheaf B S hS X).property).unit.app P ≫ p.val =
        (structureSheafificationAdjunction (structureCommRings B S hS X)
          (structureRingSheaf B S hS X).property).unit.app P ≫ q.val) :
    p = q :=
  ((structureSheafificationAdjunction (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property).homEquiv P N).injective h

end AlgebraicGeometry.Space

end
