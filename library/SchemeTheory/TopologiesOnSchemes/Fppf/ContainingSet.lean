/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fppf/ContainingSet.lean
StacksFrontier/AlgebraicGeometry/Topologies/ChangeOfSites/BigFppfSiteCofinality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; names of modules,
docstrings and proofs. It was changed by Pat Lank in 2026.
-/
module

public import Preliminaries.SetTheory.CutoffLimits
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CommonBigSites

/-!
# Big fppf sites with given schemes

## Main definitions

* `AlgebraicGeometry.BigFppfSite.ofCutoff`: a big fppf site with a given cutoff.

## Main results

* `AlgebraicGeometry.BigFppfSite.exists_containing`: every set of schemes is contained in a big fppf
  site.
* `AlgebraicGeometry.exists_bigFppfSite_le_of_lt_cof`: every big fppf site is dominated by one whose
  cutoff has cofinality above a given cardinal.

## References

* [Stacks Project, Tag 000J](https://stacks.math.columbia.edu/tag/000J)
* [Stacks Project, Tag 000X](https://stacks.math.columbia.edu/tag/000X)
* [Stacks Project, Tag 021R](https://stacks.math.columbia.edu/tag/021R)
* [Stacks Project, Tag 022J](https://stacks.math.columbia.edu/tag/022J)
-/

@[expose] public section

open CategoryTheory Cardinal

universe u

namespace AlgebraicGeometry

namespace BigFppfSite

/-- A big fppf site with cutoff `κ` and initial schemes `S₀`. The cutoff is a strong limit cardinal
such that a countable diagram of schemes of size below `κ` has the same limits and colimits among
these as among all schemes (`IsBigSchemeCutoff`, [Stacks, Tag 000J]). The coverings have a bounded
number of members, by a bound for which they form a site ([Stacks, Tag 000X]). It is reducible
because instances on its category `SchemeBelow κ` are used. -/
noncomputable abbrev ofCutoff (κ : Cardinal.{u}) (hκ : IsBigSchemeCutoff κ)
    (S₀ : Set Scheme.{u}) [Small.{u} S₀] (hS₀ : ∀ X ∈ S₀, X.size < κ) : BigFppfSite.{u} :=
  have h := exists_covBounded_isSite (IsFppfCovering (κ := κ)) (isSite_fppfCutoff κ) ∅ (by simp)
  { initialSchemes := S₀
    initialSchemes_small := inferInstance
    cutoff := κ
    isBigSchemeCutoff := hκ
    initialSchemes_mem := hS₀
    initialCoverings := ∅
    initialCoverings_small := inferInstance
    initialCoverings_supported := by simp
    coveringBound := h.choose
    coveringOrdinal := h.choose_spec.choose
    coveringOrdinal_isSuccLimit := h.choose_spec.choose_spec.1
    initialCoverings_mem := by simp
    coverings_isSite := h.choose_spec.choose_spec.2.2.1
    fppf_has_representative := h.choose_spec.choose_spec.2.2.2 }

/-- The cutoff of `ofCutoff κ hκ S₀ hS₀` is `κ`. -/
@[simp]
theorem ofCutoff_cutoff (κ : Cardinal.{u}) (hκ : IsBigSchemeCutoff κ)
    (S₀ : Set Scheme.{u}) [Small.{u} S₀] (hS₀ : ∀ X ∈ S₀, X.size < κ) :
    (ofCutoff κ hκ S₀ hS₀).cutoff = κ := rfl

/-- Every set of schemes is contained in a big fppf site. -/
theorem exists_containing (S₀ : Set Scheme.{u}) [Small.{u} S₀] :
    ∃ B : BigFppfSite.{u}, ∀ X ∈ S₀, B.Contains X := by
  obtain ⟨κ, hκ, hκS₀⟩ := exists_schemeBelow_countable_limits_colimits S₀
  exact ⟨ofCutoff κ hκ S₀ hκS₀, hκS₀⟩

/-- Every scheme is contained in a big fppf site. -/
theorem exists_contains (X : Scheme.{u}) : ∃ B : BigFppfSite.{u}, B.Contains X :=
  (exists_containing {X}).imp fun _ hB ↦ hB X rfl

end BigFppfSite

/-- For a big fppf site `B` and a cardinal `lam` there is a big fppf site whose cutoff and bound for
the coverings are at least those of `B` and whose cutoff has cofinality above `lam`. -/
theorem exists_bigFppfSite_le_of_lt_cof (B : BigFppfSite.{u}) (lam : Cardinal.{u}) :
    ∃ C : BigFppfSite.{u},
      B.cutoff ≤ C.cutoff ∧ B.coveringBound ≤ C.coveringBound ∧ lam < C.cutoff.ord.cof := by
  obtain ⟨κ, hBκ, hκ, hlam⟩ := exists_isBigSchemeCutoff_gt_of_lt_cof B.cutoff lam
  let D := BigFppfSite.ofCutoff κ hκ ∅ (by simp)
  let κ' := max ℵ₀ (max D.coveringBound B.coveringBound)
  refine ⟨{ D with
    coveringBound := κ'
    initialCoverings_mem := by simp [D]
    coverings_isSite := isSite_covBounded (isSite_fppfCutoff κ) (le_max_left _ _)
    fppf_has_representative := fun U hU ↦ ?_ }, hBκ.le,
    (le_max_right _ _).trans (le_max_right _ _), hlam⟩
  obtain ⟨V, hV, h⟩ := D.fppf_has_representative U hU
  exact ⟨V, ⟨hV.1, hV.2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩, h⟩

end AlgebraicGeometry
