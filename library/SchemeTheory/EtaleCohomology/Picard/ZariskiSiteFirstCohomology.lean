/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/ZariskiSiteFirstCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.Topology.Sheaves.Points
public import Preliminaries.CohomologyOnSites.Torsors.PicardGroupOfARingedSite
public import Preliminaries.CommutativeAlgebra.Category.Ring.UnitsFunctor
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Defs
public import Preliminaries.ModulesOnSites.Presheaf.SheafInternalHomFirstVariable
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
public import Preliminaries.ModulesOnSites.Sheaf.Picard
public import Preliminaries.ModulesOnSites.Sheaf.TensorHomAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforward
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Preliminaries.SheavesOfModules.Coherent
public import Preliminaries.SheavesOfModules.ReflexiveHull.LocalKernelPresentation
public import Preliminaries.SitesAndSheaves.Point.OpensPointFiberStalk
public import SchemeTheory.AlgebraicCurves.GlueingSquishing.GlueingPicardSequence
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.LocalHom
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.Reflexive.DualMap
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import SchemeTheory.Divisors.ReflexiveHull.DualStalk
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# The ringed site of open subsets of a scheme is locally ringed

## Main results

* `DCAG.Picard.ZariskiSite.schemeRingedSite_isLocallyRinged`: the ringed site of open subsets of a
  scheme is locally ringed.

## References

* [Stacks Project, Tag 04EU](https://stacks.math.columbia.edu/tag/04EU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.Picard.ZariskiSite

open DCAG.AlgebraicGeometry.ReflexiveModules (schemeRingedSite)

/-- The stalks of the structure sheaf on the site of open subsets of a scheme are local rings. -/
theorem isLocalRing_presheafFiber_structurePresheaf (X : Scheme.{u}) (x : ↥X) :
    IsLocalRing ↥(((Opens.pointGrothendieckTopology x).presheafFiber
      (A := CommRingCat.{u})).obj (schemeRingedSite X).O.obj) := by
  have h : IsLocalRing ↥(X.presheaf.stalk x) := inferInstance
  exact (Opens.pointFiberStalkIso x X.presheaf).commRingCatIsoToRingEquiv.symm.isLocalRing

/-- The ringed site of open subsets of a scheme is locally ringed. -/
theorem schemeRingedSite_isLocallyRinged (X : Scheme.{u}) :
    RingedSite.IsLocallyRinged (schemeRingedSite X) := by
  refine RingedSite.isLocallyRinged_of_local_stalks (schemeRingedSite X)
    (Opens.pointsGrothendieckTopology ↥X)
    (Opens.isConservativeFamilyOfPoints_pointsGrothendieckTopology ↥X) ?_
  intro p hp
  obtain ⟨x, rfl⟩ := (ObjectProperty.ofObj_iff _ p).1 hp
  exact isLocalRing_presheafFiber_structurePresheaf X x

variable (X : Scheme.{u})

/-- The group structure of the Picard group of the ringed site of open subsets of a scheme. -/
local instance zariskiPicardGroupAddCommGroup :
    AddCommGroup (DCAG.SheafOfModules.Picard.PicardGroup (schemeRingedSite X).O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf (schemeRingedSite X).O).2) :=
  DCAG.SheafOfModules.Picard.instAddCommGroupPicardGroup (schemeRingedSite X).O.obj
    (DCAG.SheafOfModules.Tensor.ringSheaf (schemeRingedSite X).O).2

end DCAG.Picard.ZariskiSite
