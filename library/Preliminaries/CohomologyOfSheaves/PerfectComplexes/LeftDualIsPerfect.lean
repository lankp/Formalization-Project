/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/LeftDualIsPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LeftDualPerfectLocal
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LocalPerfectness
public import Preliminaries.CohomologyOfSheaves.RingedSpace.KFlatResolution
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionWithFlatTermsSurjective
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
public import Preliminaries.CohomologyOfSheaves.KFlat.Defs
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RetractOfAPerfectObject
import Preliminaries.Tags.StacksAttribute

/-!
# An object of `D(O_X)` with a left dual is perfect

Let `(X, O_X)` be a ringed space and let `M` be an object of `D(O_X)` admitting a left dual `N`
in the symmetric monoidal category `D(O_X)` of Stacks 0FPB (Categories, Definition 0FFP: an
exact pairing `M ⊣ N`). Then `M` is perfect (Stacks 0FPD).

The proof is local on `X` (Stacks 08CR). Near a point, the pairing restricts to the open
subspace (`DCAG.Cohomology.LeftDualPerfect.exactPairingRestrictOpen`) and the coevaluation is
a finite sum `Σ fᵢ ⊗ gᵢ` against K-flat representatives, so that `M` is a retract of every
subcomplex of a representative containing the `fᵢ`
(`DCAG.Cohomology.LeftDualPerfect.exists_local_retract`). Applied to a canonical truncation this
bounds `M` above near the point (`DCAG.Cohomology.LeftDualPerfect.exists_isLE_restrict`);
applied to a bounded above representative whose terms are sums of extensions by zero of
structure sheaves of opens (Stacks 05T7, Stacks 05NI), and to the finite subcomplex generated near
the point by the summands carrying the `fᵢ`, it exhibits `M` near the point as a retract of a
bounded complex of finite free modules
(`DCAG.Cohomology.LeftDualPerfect.exists_isPerfect_restrict_of_isLE`), hence as perfect.

## Main results

* `DCAG.Cohomology.LeftDualPerfect.isPerfect_of_exactPairing`: Stacks 0FPD, conclusion (a).

## References

* [Stacks Project, Tag 0FPD](https://stacks.math.columbia.edu/tag/0FPD)
* [Stacks Project, Tag 0FFP](https://stacks.math.columbia.edu/tag/0FFP)
* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Tag 08CR](https://stacks.math.columbia.edu/tag/08CR)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open DCAG.SheafOfModules.DerivedMonoidal DCAG.Cohomology.MonoidalDerived

universe u d

namespace DCAG.Cohomology.LeftDualPerfect

attribute [local instance] HasDerivedCategory.standard in
/-- **Stacks 0FPD, conclusion (a).** Let `(X, O_X)` be a ringed space and let `M` be an object of
`D(O_X)` with a left dual `N` for the derived tensor product of Stacks 0FPB, that is, an exact
pairing `M ⊣ N` (Categories, Definition 0FFP). Then `M` is perfect (Tag 08CM).

The derived category of `X` is arbitrary; those of the open subspaces of `X`, which occur only in
the proof, are the standard ones. -/
theorem isPerfect_of_exactPairing (X : RingedSpace.{u, u})
    [inst : HasDerivedCategory.{d} (Mod X.sheaf)] (M N : DerivedModules X.sheaf)
    (pair : letI := derivedCategoryMonoidalCategory X; ExactPairing M N) :
    @DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, d} X inst M := by
  let : HasDerivedCategory.{d} (StrictlyPerfect.OXMod X) := inst
  refine DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_local_isPerfect M fun x => ?_
  obtain ⟨V, hxV, b, hb⟩ := exists_isLE_restrict X M N pair x
  refine ⟨V, hxV, ?_⟩
  refine DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_local_isPerfect
    (X := X.restrict V.isOpenEmbedding) _ fun y => ?_
  exact exists_isPerfect_restrict_of_isLE (X.restrict V.isOpenEmbedding) _ _
    (exactPairingRestrictOpen X V M N pair) b hb y

end DCAG.Cohomology.LeftDualPerfect
