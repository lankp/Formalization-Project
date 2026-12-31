/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/PerfectDualAtTheSpaceHypothesis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.InvertibleObjectDual
public import Preliminaries.Categories.Monoidal.Rigid
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedDualPairing
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedMonoidalStructure
public import Preliminaries.CohomologyOfSheaves.InternalHom.MonoidalStructure
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDual
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualTensorHom
public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RingedSitePerfectnessFromTheSpace
public import Preliminaries.CohomologyOnSites.DerivedLocality.InvertibilityOnACovering
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorComparison
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens

/-!
# Duals of perfect objects on a ringed space

The results on duals of perfect objects of `D(O_X)` for the ringed site of opens hold for perfect
objects on the ringed space `(X, O_X)`, since the two notions agree.

## Main results

* `DCAG.SheafOfModules.isPerfect_derivedDual_of_isPerfectSpace`: the dual of a perfect object is
  perfect.
* `DCAG.SheafOfModules.isIso_derivedTensorDualToSheafHom_of_isPerfectSpace`: the canonical morphism
  `M ⊗^L K^∨ ⟶ RSheafHom(K, M)` is an isomorphism for a perfect object `K`.

## References

* [Stacks Project, Tag 08I1](https://stacks.math.columbia.edu/tag/08I1)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open StrictlyPerfect
open DCAG.Cohomology.ModuleSections

universe u

namespace DCAG.SheafOfModules

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

variable (X : RingedSpace.{u, u}) (K M : DerivedCategory (OXMod.{u, u} X))

/-- The dual `K^∨ = RSheafHom(K, O_X)` of a perfect object `K` of `D(O_X)` is perfect. -/
@[stacks 08DQ "the dual is perfect"]
theorem isPerfect_derivedDual_of_isPerfectSpace
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X) K) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X) (derivedDual X.sheaf K) :=
  DCAG.Cohomology.PerfectComplexes.isPerfect_of_ringedSite X _
    (isPerfect_derivedDual X.sheaf K
      (DCAG.Cohomology.PerfectComplexes.isPerfect_ringedSite_of_isPerfect X K hK))

/-- For a perfect object `K` and any `M`, the canonical morphism `M ⊗^L K^∨ ⟶ RSheafHom(K, M)` is an
isomorphism. -/
@[stacks 08DQ "the first isomorphism"]
theorem isIso_derivedTensorDualToSheafHom_of_isPerfectSpace
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X) K) :
    IsIso (derivedTensorDualToSheafHom X.sheaf K M) :=
  isIso_derivedTensorDualToSheafHom_of_isPerfect X.sheaf K M
    (DCAG.Cohomology.PerfectComplexes.isPerfect_ringedSite_of_isPerfect X K hK)

end DCAG.SheafOfModules

end
