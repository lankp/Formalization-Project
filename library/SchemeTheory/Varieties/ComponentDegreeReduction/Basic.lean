/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ComponentDegreeReduction/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionEuler.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.EulerCharVanishing.Basic
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.PropertiesOfSchemes.FiberRank.Basic
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry

/-!
# Coherence of finite locally free modules of constant rank

A finite locally free module of constant rank on a locally Noetherian scheme is coherent.

## Main results

* `AlgebraicGeometry.isCoherent_of_isFiniteLocallyFreeOfRank`: the coherence.

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A finite locally free module of constant rank on a locally Noetherian scheme is coherent. See
also [Stacks, Tag 01XZ]. -/
theorem isCoherent_of_isFiniteLocallyFreeOfRank {X : Scheme.{u}} [IsLocallyNoetherian X]
    (E : X.Modules) (n : ℕ) [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n] :
    SheafOfModules.IsCoherent E :=
  @DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X _ E
    (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{u, u, u} E n)

end AlgebraicGeometry
