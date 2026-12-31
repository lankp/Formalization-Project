/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedModuleOfUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedChartRestriction

/-!
# The module on a represented algebraic space of the structure sheaf of a scheme

For an object `Z` of the big fppf site with underlying scheme `Z₀`, the associated module of
`𝒪_{Z₀}`, as a module on the algebraic space `h_Z` (`AlgebraicGeometry.Space.representedModuleOf`),
is the structure sheaf of `h_Z`.

## Main definitions

* `AlgebraicGeometry.Space.representedSmallEtaleModuleUnitIso`: the equivalence of the modules on
  the small étale sites of `Z₀` and of `h_Z` carries the structure sheaf to the structure sheaf.
* `AlgebraicGeometry.Space.representedModuleOfUnitIso`: `(𝒪_{Z₀})ᵃ ≅ 𝒪_{h_Z}`.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The equivalence `AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence` carries the
structure sheaf to the structure sheaf. -/
def representedSmallEtaleModuleUnitIso (Z : BigFppfOver B S hS) :
    (representedSmallEtaleModuleEquivalence B S hS Z).functor.obj
        (SheafOfModules.unit (representedSchemeStructureSheaf B S hS Z)) ≅
      SheafOfModules.unit (representedStructureRingSheaf B S hS Z) :=
  Iso.refl _

/-- The associated module of `𝒪_{Z₀}`, as a module on `h_Z`, is isomorphic to `𝒪_{h_Z}`. -/
def representedModuleOfUnitIso (Z : BigFppfOver B S hS) :
    representedModuleOf B S hS Z
        (SheafOfModules.unit ((BigFppfOver.toScheme B S hS).obj Z).ringCatSheaf) ≅
      SheafOfModules.unit (structureRingSheaf B S hS (schemeSpace Z)) :=
  (representedSmallEtaleModuleEquivalence B S hS Z).functor.mapIso
      (@asIso _ _ _ _ (SheafOfModules.pullbackObjUnitToUnit.{u}
        (_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj Z) Z.left.property))
        (_root_.AlgebraicGeometry.SmallEtale.isIso_pullbackObjUnitToUnit (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj Z) Z.left.property)) ≪≫
    representedSmallEtaleModuleUnitIso B S hS Z

end AlgebraicGeometry.Space
