/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/ChangeOfSites/FppfToEtaleSquares.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs. It was changed by Pat Lank in 2026.
-/
module

public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange

/-!
# The étale topology of a big fppf site

## Main definitions

* `AlgebraicGeometry.associatedBigEtaleSite`: the category of schemes of a big fppf site with its
  étale coverings.

## Main results

* `AlgebraicGeometry.bigEtaleOverTopology_le_fppfOverTopology`: on the schemes over `X` the étale
  topology is coarser than the fppf topology.

## References

* [Stacks Project, Tag 0DDM](https://stacks.math.columbia.edu/tag/0DDM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry

/-- The étale families among the coverings of a big fppf site are the étale coverings of bounded
size. -/
theorem etaleBounded_eq_fppfEtaleBounded
    (B : BigFppfSite.{u}) (E : Covering B.Schemes) :
    (B.IsCovering E ∧ IsEtaleCovering E) ↔
      CovBounded (IsEtaleCovering (κ := B.cutoff)) B.coveringBound E := by
  refine ⟨fun ⟨⟨_, hbound⟩, hetale⟩ ↦ ⟨hetale, hbound⟩, fun ⟨hetale, hbound⟩ ↦ ?_⟩
  refine ⟨⟨?_, hbound⟩, hetale⟩
  change E.2.presieve₀ ∈
    Scheme.fppfPrecoverage.comap (schemeBelowInclusion B.cutoff) E.1
  rw [Precoverage.mem_comap_iff, ← PreZeroHypercover.presieve₀_map]
  change (E.2.map (schemeBelowInclusion B.cutoff)).presieve₀ ∈
    Scheme.etalePrecoverage ((schemeBelowInclusion B.cutoff).obj E.1) at hetale
  exact Scheme.etalePrecoverage_le_fppfPrecoverage _ hetale

/-- The étale coverings of bounded size of a big fppf site form a site. -/
theorem isSite_covBounded_isEtaleCovering (B : BigFppfSite.{u}) :
    IsSite (CovBounded (IsEtaleCovering (κ := B.cutoff)) B.coveringBound) := by
  rw [← funext fun E ↦ propext (etaleBounded_eq_fppfEtaleBounded B E)]
  exact etaleCovering_isSite B

/-- The étale site on the category of schemes of a big fppf site. -/
abbrev associatedBigEtaleSite (B : BigFppfSite.{u}) : BigEtaleSite.{u} where
  S₀ := ∅
  small_S₀ := inferInstance
  cutoff := B.cutoff
  isBigSchemeCutoff := B.isBigSchemeCutoff
  mem_cutoff_of_mem := by simp
  initialCoverings := ∅
  small_initialCoverings := inferInstance
  initial_objects_mem := by simp
  initialCoverings_etale := by simp
  coveringBound := B.coveringBound
  coveringOrdinal := B.coveringOrdinal
  coveringOrdinal_isSuccLimit := B.coveringOrdinal_isSuccLimit
  initialCoverings_bounded := by simp
  coverings_isSite := isSite_covBounded_isEtaleCovering B
  exists_covering_rep E hE :=
    let ⟨E', hE', hEq⟩ := etaleCovering_has_representative B E hE
    ⟨E', (etaleBounded_eq_fppfEtaleBounded B E').mp hE', hEq⟩

/-- The étale topology on the schemes of a big fppf site is coarser than the fppf topology. -/
theorem associatedEtaleTopology_le_fppfTopology
    (B : BigFppfSite.{u}) :
    (associatedBigEtaleSite B).topology ≤ B.topology :=
  Precoverage.toGrothendieck_mono fun X _ ⟨E, hR, hE⟩ ↦
    ⟨E, hR, ((etaleBounded_eq_fppfEtaleBounded B ⟨X, E⟩).mpr hE).1⟩

/-- The étale topology on the `X`-schemes of a big fppf site is coarser than the fppf topology. -/
@[stacks 0DDM "étale coverings are fppf on the slice"]
theorem bigEtaleOverTopology_le_fppfOverTopology
    (B : BigFppfSite.{u}) (X : B.Schemes) :
      BigEtaleOver.topology (associatedBigEtaleSite B) X.1 X.2 ≤
      B.topology.over X := by
  apply Precoverage.toGrothendieck_le_iff_le_toPrecoverage.mpr
  intro Y R hR
  obtain ⟨E, hR, hE⟩ :=
    (BigEtaleOver.mem_precoverage_iff _ _ _).mp hR
  rw [GrothendieckTopology.mem_toPrecoverage_iff, hR, GrothendieckTopology.mem_over_iff]
  let p := Over.forget ((associatedBigEtaleSite B).obj X.1 X.2)
  let E' : Covering (associatedBigEtaleSite B).Scheme :=
    ⟨Y.left, E.map p⟩
  have hE' : (associatedBigEtaleSite B).IsCovering E' := hE
  have hmem : (E.presieve₀.map (Over.forget X)) ∈
      (associatedBigEtaleSite B).precoverage Y.left := by
    refine ⟨E.map p, ?_, hE'⟩
    rw [← PreZeroHypercover.presieve₀_map]
  have heq : Sieve.overEquiv Y (Sieve.generate E.presieve₀) =
      Sieve.generate (E.presieve₀.map p) := by
    change Sieve.functorPushforward p (Sieve.generate E.presieve₀) = _
    exact Sieve.generate_map_eq_functorPushforward p |>.symm
  rw [heq]
  exact associatedEtaleTopology_le_fppfTopology B Y.left
    (Precoverage.generate_mem_toGrothendieck hmem)

/-- The identity functor on the `X`-schemes of a big fppf site is continuous from the étale to the
fppf topology. -/
instance changeOfTopology_isContinuous
    (B : BigFppfSite.{u}) (X : B.Schemes) :
    (𝟭 (Over X)).IsContinuous
      (BigEtaleOver.topology (associatedBigEtaleSite B) X.1 X.2)
      (B.topology.over X) :=
  let J := BigEtaleOver.topology (associatedBigEtaleSite B) X.1 X.2
  let h := bigEtaleOverTopology_le_fppfOverTopology B X
  { op_comp_isSheaf_of_types := fun G ↦ by
      change Presieve.IsSheaf J G.obj
      exact (isSheaf_iff_isSheaf_of_type _ _).1 (G.property.of_le h) }

end AlgebraicGeometry
