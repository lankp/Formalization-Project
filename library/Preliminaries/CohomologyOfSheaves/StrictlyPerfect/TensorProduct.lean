/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfect/TensorProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.RingedSiteComparison
import Preliminaries.CohomologyOnSites.StrictlyPerfect.TensorOfStrictlyPerfectComplexes

/-!
# The tensor product of strictly perfect complexes on a ringed space

The total tensor complex of two strictly perfect complexes of modules on a ringed space is strictly
perfect.

## Main results

* `StrictlyPerfect.isStrictlyPerfect_tensorComplex`: the statement above.

## References

* [Stacks Project, Tag 09J2](https://stacks.math.columbia.edu/tag/09J2)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace StrictlyPerfect

universe u

/-- The total tensor complex of two strictly perfect complexes of `O_X`-modules is strictly perfect.
It is the statement for ringed sites, on the site of opens of `X`. -/
@[stacks 09J2]
theorem isStrictlyPerfect_tensorComplex (X : RingedSpace.{u, u})
    (E F : CochainComplex (OXMod.{u, u} X) ℤ) (hE : IsStrictlyPerfect E)
    (hF : IsStrictlyPerfect F) :
    IsStrictlyPerfect
      (((DCAG.SheafOfModules.Tensor.tensorComplex X.sheaf).obj E).obj F) :=
  (RingedSpace.isStrictlyPerfect_iff X _).2
    (DCAG.SheafOfModules.Tensor.isStrictlyPerfect_tensorComplex X.sheaf E F
      ((RingedSpace.isStrictlyPerfect_iff X E).1 hE) ((RingedSpace.isStrictlyPerfect_iff X F).1 hF))

end StrictlyPerfect
