/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ComponentMultiplicity/ZeroDimensional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.GlobalGeneration.ZeroDimensionalSupport
public import SchemeTheory.Varieties.ComponentDegrees.Basic
public import SchemeTheory.Varieties.ComponentDegrees.Rank
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.EulerCharDirectSum.Basic
public import SchemeTheory.Varieties.LiftInvertible.DisjointCover
public import SchemeTheory.Varieties.PicSurjectiveFinite.Basic

/-!
# Proper schemes of dimension zero over a field are discrete

A scheme of dimension at most zero that is proper over a field has discrete underlying space.

## Main results

The elided prefix is `DCAG.AlgebraicGeometry.ComponentDegrees`.

* `discreteTopology_of_isProper_of_topologicalKrullDim_le_zero`: the discreteness.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.ComponentDegrees

/-- A scheme of dimension at most zero that is proper over a field has discrete underlying space.
See also [EGA, 0 14.1.9]. -/
theorem discreteTopology_of_isProper_of_topologicalKrullDim_le_zero (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (hX0 : topologicalKrullDim X ≤ 0) :
    DiscreteTopology (X : Type u) :=
  have : IsNoetherian X := isNoetherian_of_isProper_over_field k f
  _root_.AlgebraicGeometry.discrete_of_noetherian_topologicalKrullDim_le_zero hX0

end DCAG.AlgebraicGeometry.ComponentDegrees
