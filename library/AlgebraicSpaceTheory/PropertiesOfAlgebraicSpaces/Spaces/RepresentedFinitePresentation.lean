/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherent
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationSiteEquivalence

/-!
# Finite presentation across the comparison of the two small étale sites of a scheme

Let `U` be an object of the big fppf site over `S`.

## Main results

* `AlgebraicGeometry.Space.isFinitePresentation_representedSmallEtaleModule_iff`: **finite
  presentation is invariant under the comparison of the two small étale sites.**
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (U : BigFppfOver B S hS)

/-- A module on the small étale site of the scheme underlying `U` is of finite presentation
exactly when the `𝒪`-module it becomes on the small étale site of the algebraic space `yoneda.obj U`
is. -/
theorem isFinitePresentation_representedSmallEtaleModule_iff
    (M : SheafOfModules.{u} (representedSchemeStructureSheaf B S hS U)) :
    M.IsFinitePresentation ↔
      (representedSmallEtaleModule B S hS U M).IsFinitePresentation := by
  let (V : _root_.AlgebraicGeometry.SmallEtale (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property) :
      HasSheafify ((representedSchemeSmallEtaleTopology B S hS U).over V)
        AddCommGrpCat.{u} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let (V : SmallEtale B S hS (yoneda.obj U)) :
      HasSheafify ((SmallEtale.topology B S hS (yoneda.obj U)).over V) AddCommGrpCat.{u} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  exact DCAG.SheafOfModules.isFinitePresentation_reindex_iff
    (representedSmallEtaleEquivalence B S hS U)
    (representedSchemeStructureSheaf B S hS U) M

end AlgebraicGeometry.Space
