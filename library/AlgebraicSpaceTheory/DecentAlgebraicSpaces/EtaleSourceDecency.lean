/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/EtaleSourceDecency.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Stalk
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Permanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint

/-!
# Decency along étale morphisms

## Main results

* `AlgebraicGeometry.Space.isDecentSpace_of_isEtale`: an algebraic space étale over a decent
  algebraic space is decent

## References

* [Stacks Project, Tag 0ABU](https://stacks.math.columbia.edu/tag/0ABU)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- An algebraic space étale over a decent algebraic space is decent ([Stacks, Tag 0ABU]). -/
@[stacks 0ABU "decent"]
theorem isDecentSpace_of_isEtale (f : X ⟶ Y) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hf : IsEtale B S hS f)
    (hdec : IsDecentSpace B S hS Y) :
    IsDecentSpace B S hS X :=
  (isDecentSpace_iff_hasFiniteChartAndRelationFibersAtEveryPoint B S hS X hX).2
    (hasFiniteChartAndRelationFibersAtEveryPoint_of_isEtale B S hS f hf
      ((isDecentSpace_iff_hasFiniteChartAndRelationFibersAtEveryPoint B S hS Y hY).1 hdec))

end AlgebraicGeometry.Space

end
