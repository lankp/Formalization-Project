/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StructureSheafChartRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit

/-!
# The pullback of the structure sheaf

## Main definitions

* `AlgebraicGeometry.Space.modulePullbackUnitIso`: the pullback of the structure sheaf is the
  structure sheaf.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- The pullback of the structure sheaf is the structure sheaf. -/
def modulePullbackUnitIso (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X X' : AlgebraicSpaces B S hS} (h : X' ⟶ X) :
    (modulePullback B S hS h).obj
        (SheafOfModules.unit
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))) ≅
      SheafOfModules.unit
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X'.1 X'.2).O)) :=
  (DCAG.Sheaves.RingedToposModules.pullbackModulesObjUnitIso
    (smallEtaleRingedToposModulesHom B S hS h)).symm

end AlgebraicGeometry.Space

end
