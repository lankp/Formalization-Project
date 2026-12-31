/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleFpqcDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModulePullbackPermanence
public import Preliminaries.Tags.StacksAttribute

/-!
# Relative flatness over a flat morphism

## Main results

* `AlgebraicGeometry.Space.isFlatOver_comp_of_isFlat`: a module flat over `Y` is flat over `Z` if
  `Y` is flat over `Z`.

## References

* [Stacks Project, Tag 05VX](https://stacks.math.columbia.edu/tag/05VX)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A quasi-coherent module flat over `Y` is flat over `Z` if `g : Y ⟶ Z` is flat. -/
theorem isFlatOver_comp_of_isFlat {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Modules.{u, u} B S hS X.1 X.2) [F.IsQuasicoherentOnSite]
    (hF : IsFlatOver B S hS X.2 f.hom F) (hg : IsFlat B S hS g.hom) :
    IsFlatOver B S hS X.2 (f ≫ g).hom F := by
  rw [isFlatOver_iff_forall_isFlatOverAtGeometricPoint B S hS f F] at hF
  rw [isFlatOver_iff_forall_isFlatOverAtGeometricPoint B S hS (f ≫ g) F]
  exact fun xbar ↦ isFlatOverAtGeometricPoint_comp B S hS f g F xbar (hF xbar)
    (isFlatAt_of_isFlat B S hS g.hom hg _)

end AlgebraicGeometry.Space

end
