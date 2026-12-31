/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ExactPushforwardCounit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback

/-!
# The derived pushforward along a morphism with exact pushforward

Let `f : X ⟶ Y` be a morphism of ringed spaces whose pushforward of sheaves of modules is exact.
Then `Rf_*` is computed by `f_*` on every complex.

## Main results

* `DCAG.Cohomology.ExactPushforwardAdjunction.isIso_derivedPushforwardUnit_app`: the comparison
  `f_* K ⟶ Rf_* K` is an isomorphism.

## References

* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

noncomputable section

namespace DCAG.Cohomology.ExactPushforwardAdjunction

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [PreservesFiniteColimits (modulePushforward f)]

/-- If the pushforward of sheaves of modules along `f` is exact, then the comparison
`f_* K ⟶ Rf_* K` is an isomorphism for every complex `K`. -/
instance isIso_derivedPushforwardUnit_app
    (K : HomotopyCategory (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)) :
    IsIso ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardUnit f).app K) := by
  have h1 : IsIso ((modulePushforward f).mapDerivedCategoryFactorsh.inv.app K) := inferInstance
  have h2 : IsIso ((DCAG.ClosedImmersion.mapDerivedCategoryIsoTotalRightDerived
      (modulePushforward f)).hom.app (DerivedCategory.Qh.obj K)) := inferInstance
  rw [← DCAG.ClosedImmersion.mapDerivedCategoryIsoTotalRightDerived_fac_app
    (modulePushforward f) K]
  exact IsIso.comp_isIso' h1 h2

end DCAG.Cohomology.ExactPushforwardAdjunction

end

end
