/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/PerfectDualAtTheSpaceHypothesis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.InvertibleObjectDual
public import Preliminaries.Categories.Monoidal.Rigid
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurrySourceNaturality
public import Preliminaries.CohomologyOnSites.Monoidal.InterfaceDerivedTensorComparison
public import Preliminaries.CohomologyOnSites.Perfect.DualityPairing
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedDualPairing
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedMonoidalStructure
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDual
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorInternalHom
public import Preliminaries.CohomologyOnSites.DerivedLocality.InvertibilityOnACovering
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationPerfect
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDual
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualTensorHom
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RingedSitePerfectnessFromTheSpace

import Preliminaries.Tags.StacksAttribute

/-!
# Duals of perfect objects on a ringed space

Let `(X, O_X)` be a ringed space and let `K` be a perfect object of `D(O_X)`, in the ringed-space
sense `DCAG.Cohomology.PerfectComplexes.IsPerfect` of [Stacks, Tag 08CM]. Then the dual
`K^∨ = RSheafHom(K, O_X)` is perfect; `(K^∨)^∨ ≅ K`; `M ⊗^L_{O_X} K^∨ ≅ RSheafHom(K, M)` for
every `M`; and `H⁰(X, M ⊗^L_{O_X} K^∨) = Hom_{D(O_X)}(K, M)`.

These are deduced from the same assertions for `AlgebraicGeometry.RingedSite.IsPerfect` at the
site of opens, the notion of [Stacks, Tag 08G5], through
`DCAG.Cohomology.PerfectComplexes.isPerfect_ringedSite_of_isPerfect`.

## Main results

* `DCAG.SheafOfModules.isPerfect_derivedDual_of_isPerfectSpace`: the dual of a perfect object
  is perfect.
* `DCAG.SheafOfModules.isIso_derivedBidualMap_of_isPerfectSpace` and
  `DCAG.SheafOfModules.derivedBidualIsoOfIsPerfectSpace`: a perfect object is isomorphic to its
  bidual.
* `DCAG.SheafOfModules.isIso_derivedTensorDualToSheafHom_of_isPerfectSpace`:
  `M ⊗^L_{O_X} K^∨ ≅ RSheafHom(K, M)`.
* `DCAG.SheafOfModules.bijective_derivedTensorDualGlobalSectionsMap_of_isPerfectSpace` and
  `DCAG.SheafOfModules.derivedTensorDualGlobalSectionsAddEquivOfIsPerfectSpace`:
  `H⁰(X, M ⊗^L_{O_X} K^∨) = Hom_{D(O_X)}(K, M)`.

## References

* [Stacks Project, Lemma 20.50.5 (Tag 08DQ)](https://stacks.math.columbia.edu/tag/08DQ)
* [Stacks Project, Definition 20.46.4 (Tag 08CM)](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Definition 20.48.1 (Tag 08G5)](https://stacks.math.columbia.edu/tag/08G5)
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

/-- Let `(X, O_X)` be a ringed space and let `K` be a perfect object of `D(O_X)` in the sense of
[Stacks, Tag 08CM]. Then the dual `K^∨ = RSheafHom(K, O_X)` is perfect in that same sense. -/
@[stacks 08DQ "the first assertion with perfectness in the RINGED-SPACE reading of Tag 08CM on \
both sides, rather than the site reading of Tag 08G5 that \
`DCAG.SheafOfModules.isPerfect_derivedDual` uses; the two are equivalent by \
`DCAG.Cohomology.PerfectComplexes.isPerfect_of_ringedSite` and \
`DCAG.Cohomology.PerfectComplexes.isPerfect_ringedSite_of_isPerfect`"]
theorem isPerfect_derivedDual_of_isPerfectSpace
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X) K) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X) (derivedDual X.sheaf K) :=
  DCAG.Cohomology.PerfectComplexes.isPerfect_of_ringedSite X _
    (isPerfect_derivedDual X.sheaf K
      (DCAG.Cohomology.PerfectComplexes.isPerfect_ringedSite_of_isPerfect X K hK))

/-- For a perfect object `K` of `D(O_X)` in the sense of [Stacks, Tag 08CM] and any object `M`, the
canonical map of [Stacks, Tag 08I1]

`M ⊗^L_{O_X} K^∨ ⟶ RSheafHom(K, M)`

is an isomorphism. -/
@[stacks 08DQ "the third assertion with perfectness in the RINGED-SPACE reading of Tag 08CM \
rather than the site reading of Tag 08G5 that \
`DCAG.SheafOfModules.isIso_derivedTensorDualToSheafHom_of_isPerfect` uses"]
theorem isIso_derivedTensorDualToSheafHom_of_isPerfectSpace
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X) K) :
    IsIso (derivedTensorDualToSheafHom X.sheaf K M) :=
  isIso_derivedTensorDualToSheafHom_of_isPerfect X.sheaf K M
    (DCAG.Cohomology.PerfectComplexes.isPerfect_ringedSite_of_isPerfect X K hK)

end DCAG.SheafOfModules

end
