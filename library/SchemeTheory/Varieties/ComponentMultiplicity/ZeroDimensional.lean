/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ComponentMultiplicity/ZeroDimensional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.GlobalGeneration.ZeroDimensionalSupport
public import SchemeTheory.Varieties.ComponentDegrees.Basic
public import SchemeTheory.Varieties.ComponentDegrees.Rank
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Curve.Degree
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.EulerCharDirectSum.Basic
public import SchemeTheory.Varieties.EulerCharIso.Basic
public import Preliminaries.SheavesOfModules.InvertibleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.Varieties.Basic

/-!
# The component formula of Stacks Tag 0AYW in dimension zero

On a scheme of dimension at most zero the index set of the sum in Stacks Tag 0AYW is empty, so the
component formula asserts that the degree of a finite locally free sheaf vanishes. This holds for
an invertible sheaf on a scheme proper over a field, and for a finite locally free sheaf of rank
`r` isomorphic to the direct sum of `r` copies of the structure sheaf.

## Main results

In the namespace `AlgebraicGeometry`:

In the namespace `DCAG.AlgebraicGeometry.ComponentDegrees`:

* `discreteTopology_of_isProper_of_topologicalKrullDim_le_zero`: a scheme of dimension at most
  zero proper over a field has discrete underlying space.

## References

* [Stacks Project, Tag 0AYW](https://stacks.math.columbia.edu/tag/0AYW)
* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.ComponentDegrees

/-- **A scheme of dimension at most zero that is proper over a field has discrete underlying
space.** -/
@[ega "0 14.1.9" "necessity, special case"]
public theorem discreteTopology_of_isProper_of_topologicalKrullDim_le_zero (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (hX0 : topologicalKrullDim X ≤ 0) :
    DiscreteTopology (X : Type u) :=
  have : IsNoetherian X := isNoetherian_of_isProper_over_field k f
  _root_.AlgebraicGeometry.discrete_of_noetherian_topologicalKrullDim_le_zero hX0

end DCAG.AlgebraicGeometry.ComponentDegrees

end
