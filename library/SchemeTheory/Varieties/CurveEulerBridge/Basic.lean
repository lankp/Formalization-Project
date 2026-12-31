/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveEulerBridge/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.Varieties.ComponentDegrees.Basic
public import SchemeTheory.Varieties.ComponentDegrees.Rank
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Curve.Degree

/-!
# Coherent sheaves on a scheme proper over a field

A scheme proper over a field is locally Noetherian. Hence its structure sheaf and every finite
locally free sheaf of constant rank on it are coherent.

## Main results

* `DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit`: the structure sheaf of a scheme proper
  over a field is coherent.
* `DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank`: a finite
  locally free sheaf of constant rank on it is coherent.

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

public section

open CategoryTheory AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.CurveEulerBridge

universe u

/-- The structure sheaf of a scheme proper over a field is coherent. -/
theorem isCoherent_unit (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] :
    (SheafOfModules.unit X.ringCatSheaf).IsCoherent :=
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  CoherenceCriteria.structureSheaf_isCoherent X

/-- A finite locally free sheaf of constant rank on a scheme proper over a field is coherent. -/
theorem isCoherent_of_isFiniteLocallyFreeOfRank (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (E : X.Modules) (rank : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E rank] : E.IsCoherent :=
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : SheafOfModules.IsFiniteLocallyFree.{u, u, u} E :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree E rank
  CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X E

end DCAG.AlgebraicGeometry.CurveEulerBridge
