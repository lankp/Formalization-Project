/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Etale/Existence.lean
StacksFrontier/AlgebraicGeometry/Topologies/ChangeOfSites/EtaleSiteOfFppfSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules, docstrings and proofs. It was changed by Pat
Lank in 2026.
-/
module

public import Preliminaries.SetTheory.CutoffLimits
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CommonBigSites
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleDenseSubsite

/-!
# Big étale sites with given schemes

## Main definitions

* `AlgebraicGeometry.BigEtaleSite.ofCutoff`: a big étale site with a given cutoff, given schemes and
  given coverings.
* `AlgebraicGeometry.BigEtaleSite.ofSet`: a big étale site with a given set of schemes.
* `AlgebraicGeometry.bigEtaleSiteOfFppfSite`: a big étale site on the schemes of a big fppf site.

## Main results

* `AlgebraicGeometry.BigEtaleSite.contains_ofSet`: `ofSet S₀` contains the schemes of `S₀`.

## References

* [Stacks Project, Tag 000J](https://stacks.math.columbia.edu/tag/000J)
* [Stacks Project, Tag 000X](https://stacks.math.columbia.edu/tag/000X)
* [Stacks Project, Tag 021A](https://stacks.math.columbia.edu/tag/021A)
-/

@[expose] public section

open Cardinal CategoryTheory

universe u

namespace AlgebraicGeometry

namespace BigEtaleSite

/-- A bound for the number of members of an étale covering of the schemes of size below `κ`, with a
limit ordinal: the coverings within the bound contain `Cov₀`, form a site and represent every étale
covering up to combinatorial equivalence ([Stacks, Tag 000X]). -/
noncomputable def boundedCoverings (κ : Cardinal.{u})
    (Cov₀ : Set (Covering.{u + 1, u, u + 1} (SchemeBelow κ))) [Small.{u + 1} Cov₀]
    (hCov₀ : ∀ 𝒰 ∈ Cov₀, IsEtaleCovering 𝒰) :
    {p : Cardinal.{u + 1} × Ordinal.{u + 1} //
      Order.IsSuccLimit p.2 ∧
      (∀ 𝒰 ∈ Cov₀, CovBounded IsEtaleCovering p.1 𝒰) ∧
      IsSite (CovBounded (IsEtaleCovering (κ := κ)) p.1) ∧
      ∀ 𝒰 : Covering (SchemeBelow κ), IsEtaleCovering 𝒰 →
        ∃ 𝒱 : Covering (SchemeBelow κ),
          CovBounded IsEtaleCovering p.1 𝒱 ∧ Covering.CombEquiv 𝒰 𝒱} :=
  have h := exists_covBounded_isSite (IsEtaleCovering (κ := κ)) (isSite_etaleCutoff κ) Cov₀ hCov₀
  ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec⟩

/-- A big étale site with cutoff `κ`, initial schemes `S₀` and initial coverings `Cov₀`. The cutoff
is a strong limit cardinal such that a countable diagram of schemes of size below `κ` has the same
limits and colimits among these as among all schemes (`IsBigSchemeCutoff`, [Stacks, Tag 000J]). The
coverings are those within the bound of `boundedCoverings`. -/
noncomputable def ofCutoff (κ : Cardinal.{u}) (hκ : IsBigSchemeCutoff κ)
    (S₀ : Set AlgebraicGeometry.Scheme.{u}) [Small.{u} S₀] (hS₀ : ∀ X ∈ S₀, X.size < κ)
    (Cov₀ : Set (Covering.{u + 1, u, u + 1} (SchemeBelow κ))) [Small.{u + 1} Cov₀]
    (hobj : ∀ 𝒰 ∈ Cov₀, (schemeBelowInclusion κ).obj 𝒰.1 ∈ S₀ ∧
      ∀ i, (schemeBelowInclusion κ).obj (𝒰.2.X i) ∈ S₀)
    (hCov₀ : ∀ 𝒰 ∈ Cov₀, IsEtaleCovering 𝒰) :
    BigEtaleSite.{u} where
  S₀ := S₀
  small_S₀ := inferInstance
  cutoff := κ
  isBigSchemeCutoff := hκ
  mem_cutoff_of_mem := hS₀
  initialCoverings := Cov₀
  small_initialCoverings := inferInstance
  initial_objects_mem := hobj
  initialCoverings_etale := hCov₀
  coveringBound := (boundedCoverings κ Cov₀ hCov₀).1.1
  coveringOrdinal := (boundedCoverings κ Cov₀ hCov₀).1.2
  coveringOrdinal_isSuccLimit := (boundedCoverings κ Cov₀ hCov₀).2.1
  initialCoverings_bounded := (boundedCoverings κ Cov₀ hCov₀).2.2.1
  coverings_isSite := (boundedCoverings κ Cov₀ hCov₀).2.2.2.1
  exists_covering_rep := (boundedCoverings κ Cov₀ hCov₀).2.2.2.2

section OfCutoff

variable {κ : Cardinal.{u}} {hκ : IsBigSchemeCutoff κ} {S₀ : Set AlgebraicGeometry.Scheme.{u}}
  [Small.{u} S₀] {hS₀ : ∀ X ∈ S₀, X.size < κ}
  {Cov₀ : Set (Covering.{u + 1, u, u + 1} (SchemeBelow κ))} [Small.{u + 1} Cov₀]
  {hobj : ∀ 𝒰 ∈ Cov₀, (schemeBelowInclusion κ).obj 𝒰.1 ∈ S₀ ∧
    ∀ i, (schemeBelowInclusion κ).obj (𝒰.2.X i) ∈ S₀}
  {hCov₀ : ∀ 𝒰 ∈ Cov₀, IsEtaleCovering 𝒰}

/-- The cutoff of `ofCutoff κ …` is `κ`. -/
@[simp]
theorem cutoff_ofCutoff :
    (ofCutoff κ hκ S₀ hS₀ Cov₀ hobj hCov₀).cutoff = κ := rfl

/-- The initial schemes of `ofCutoff κ hκ S₀ …` are `S₀`. -/
@[simp]
theorem s₀_ofCutoff :
    (ofCutoff κ hκ S₀ hS₀ Cov₀ hobj hCov₀).S₀ = S₀ := rfl

end OfCutoff

/-- A big étale site contains its initial schemes. -/
theorem contains_of_mem_s₀ (B : BigEtaleSite.{u}) {X : AlgebraicGeometry.Scheme.{u}}
    (hX : X ∈ B.S₀) : B.Contains X := B.mem_cutoff_of_mem X hX

/-- A big étale site with the initial schemes `S₀`. -/
noncomputable def ofSet (S₀ : Set AlgebraicGeometry.Scheme.{u}) [Small.{u} S₀] :
    BigEtaleSite.{u} :=
  ofCutoff (exists_schemeBelow_countable_limits_colimits S₀).choose
    (exists_schemeBelow_countable_limits_colimits S₀).choose_spec.1
    S₀ (exists_schemeBelow_countable_limits_colimits S₀).choose_spec.2 ∅ (by simp) (by simp)

/-- The initial schemes of `ofSet S₀` are `S₀`. -/
@[simp]
theorem s₀_ofSet (S₀ : Set AlgebraicGeometry.Scheme.{u}) [Small.{u} S₀] :
    (ofSet S₀).S₀ = S₀ := rfl

/-- The site `ofSet S₀` contains the schemes of `S₀`. -/
theorem contains_ofSet (S₀ : Set AlgebraicGeometry.Scheme.{u}) [Small.{u} S₀]
    {X : AlgebraicGeometry.Scheme.{u}} (hX : X ∈ S₀) : (ofSet S₀).Contains X :=
  (ofSet S₀).contains_of_mem_s₀ hX

/-- There is a big étale site. -/
instance nonempty : Nonempty BigEtaleSite.{u} := ⟨ofSet ∅⟩

end BigEtaleSite

/-- A big étale site on the schemes of a big fppf site. -/
noncomputable def bigEtaleSiteOfFppfSite (B : BigFppfSite.{u}) : BigEtaleSite.{u} :=
  .ofCutoff B.cutoff B.isBigSchemeCutoff ∅ (by simp) ∅ (by simp) (by simp)

end AlgebraicGeometry
