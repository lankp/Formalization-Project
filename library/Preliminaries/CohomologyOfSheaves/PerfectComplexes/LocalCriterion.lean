/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/LocalCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.MappingCone
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.NestedRestriction
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
import Preliminaries.Categories.Functor.NatIsoMonoEpi
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma

/-!
# The local criterion for perfectness

## Main results

* `AlgebraicGeometry.RingedSpace.isPerfect_of_strictlyPerfect_local_models`: an object of the
  derived category of a ringed space that is locally isomorphic in the derived category to strictly
  perfect complexes is perfect.

## References

* [Stacks Project, Tag 08CN](https://stacks.math.columbia.edu/tag/08CN)
* [Stacks Project, Tag 08C9](https://stacks.math.columbia.edu/tag/08C9)
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace

universe u d d'

/-- Let `K` be an object of the derived category of `X`, represented by a complex `F`. If on the
members of an open cover the restrictions of `F` are isomorphic in the derived category to strictly
perfect complexes, then `K` is perfect. -/
@[stacks 08CN "local_criterion"]
theorem isPerfect_of_strictlyPerfect_local_models (X : RingedSpace.{u, u})
    [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    [∀ U : Opens X.carrier, HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]
    (K : DerivedCategory (OXMod.{u, u} X))
    (h : ∃ F : CochainComplex (OXMod.{u, u} X) ℤ,
      Nonempty (DerivedCategory.Q.obj F ≅ K) ∧
        ∃ (I : Type u) (U : I → Opens X.carrier), (⨆ i, U i) = ⊤ ∧
          ∀ i : I, ∃ P : CochainComplex
            (OXMod.{u, u} (X.restrict (U i).isOpenEmbedding)) ℤ,
            IsStrictlyPerfect P ∧
              Nonempty (DerivedCategory.Q.obj P ≅
                DerivedCategory.Q.obj (restrictComplex F (U i)))) :
    IsPerfect K := by
  obtain ⟨F, hFK, I, U, hU, hP⟩ := h
  refine ⟨F, isPerfectComplex_of_local_roofs fun x ↦ ?_, hFK⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU ▸ trivial : x ∈ ⨆ i, U i)
  obtain ⟨P, hPs, hPF⟩ := hP i
  exact ⟨U i, hi, P, hPs, (CochainComplex.quasiIsoRoof_iff_nonempty_iso _ _).2 hPF⟩

end AlgebraicGeometry.RingedSpace

end
