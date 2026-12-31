/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TotalDirectImage/PreimageSectionsVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
public import Mathlib.Topology.Sheaves.MayerVietoris
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.DerivedSectionsOfAPushforward
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCoverVanishing.PreimageUniformBound

/-!
# Vanishing of the cohomology of preimages in large degrees

## Main results

* `AlgebraicGeometry.exists_isBasis_isZero_rightDerivedPlus_sectionsOnPreimage`: for a quasi-compact
  and quasi-separated morphism to a quasi-compact scheme, the cohomology of quasi-coherent modules
  over the preimages of a basis is zero from one degree on.

## References

* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-- Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism with `S` quasi-compact.  There
are an `N` and a basis `B` of the opens of `S` such that `Rᵖ Γ(f⁻¹ V, -)` is zero on the
quasi-coherent `𝒪_X`-modules for `V ∈ B` and `p ≥ N`. -/
theorem exists_isBasis_isZero_rightDerivedPlus_sectionsOnPreimage {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace S] :
    ∃ (N : ℕ) (B : Set S.Opens), Opens.IsBasis B ∧
      ∀ V ∈ B, ∀ M : X.Modules, M.IsQuasicoherent → ∀ p : ℤ, (N : ℤ) ≤ p →
        IsZero (((secF X.ringCatSheaf (f ⁻¹ᵁ V)).rightDerivedPlus p).obj M) := by
  obtain ⟨n, B, hB, -, hvan⟩ :=
    DCAG.Cohomology.AffineCover.exists_isZero_hgroup_preimage_of_isBasis f
  refine ⟨n, B, hB, fun V hV M hM p hp ↦ ?_⟩
  have : M.IsQuasicoherent := hM
  have : (secF X.ringCatSheaf (f ⁻¹ᵁ V)).Additive := secFAdditive X.ringCatSheaf (f ⁻¹ᵁ V)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by lia : 0 ≤ p)
  exact (DCAG.DerivedIndexing.isZero_rightDerivedPlus_obj_iff
    (secF X.ringCatSheaf (f ⁻¹ᵁ V)) hk M).2 (hvan V hV M hM k (by lia))

end AlgebraicGeometry

end
