/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/RepresentativeIndependence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LocalCriterion
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.MappingCone
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.NestedRestriction
import Preliminaries.Categories.Functor.NatIsoMonoEpi
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma

/-!
# Perfectness is independent of the representative

## Main results

* `AlgebraicGeometry.RingedSpace.isPerfectComplex_of_isPerfect_representation`: every complex that
  represents a perfect object of the derived category is perfect.

## References

* [Stacks Project, Tag 08CN](https://stacks.math.columbia.edu/tag/08CN)
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace

universe u d

variable {X : RingedSpace.{u, u}}

/-- Every complex that represents a perfect object of the derived category of `𝒪_X`-modules is
perfect. -/
@[stacks 08CN "representative_independence"]
theorem isPerfectComplex_of_isPerfect_representation
    [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    {K : DerivedCategory (OXMod.{u, u} X)} (hK : IsPerfect K)
    {F : CochainComplex (OXMod.{u, u} X) ℤ}
    (hF : Nonempty (DerivedCategory.Q.obj F ≅ K)) :
    IsPerfectComplex F := by
  obtain ⟨E, hE, ⟨eEK⟩⟩ := hK
  obtain ⟨eFK⟩ := hF
  exact (isPerfectComplex_iff_of_quasiIsoRoof
    ((CochainComplex.quasiIsoRoof_iff_nonempty_iso E F).2 ⟨eEK ≪≫ eFK.symm⟩)).1 hE

end AlgebraicGeometry.RingedSpace

end
