/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/PerfectDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDual
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOnSites.Perfect.Duals
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction

/-!
# The dual of a perfect object on a ringed space

## Main results

* `DCAG.SheafOfModules.isPerfect_derivedDual`: the dual `K^∨ = RSheafHom(K, O_X)` of a perfect
  object `K` of the derived category of a ringed space is perfect.

## References

* [Stacks Project, Tag 08DQ](https://stacks.math.columbia.edu/tag/08DQ)
* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.Cohomology.ModuleSections

universe u

namespace DCAG.SheafOfModules

attribute [local instance 10000] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

variable
  [∀ V : Opens X, HasSheafify ((Opens.grothendieckTopology X).over V) AddCommGrpCat.{u}]
  [∀ V : Opens X,
    ((Opens.grothendieckTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The dual `K^∨ = RSheafHom(K, O_X)` of a perfect object `K` of `D(O_X)` is perfect. -/
@[stacks 08DQ "the dual of a perfect object is perfect"]
theorem isPerfect_derivedDual (K : DerivedCategory (StructureSheafModules Rc))
    (hK : (ringedSite Rc).IsPerfect K) :
    (ringedSite Rc).IsPerfect (derivedDual Rc K) :=
  RingedSite.isPerfect_derivedDual (ringedSite Rc) K hK

end DCAG.SheafOfModules

end
