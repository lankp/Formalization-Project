/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/ChangeOfSites/FppfToEtaleSquares.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: corrected; reduced to the declarations that this library needs; names of modules.
It was changed by Pat Lank in 2026; results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.CategoryTheory.Functor.Flat
public import SchemeTheory.TopologiesOnSchemes.BigSites.LeftKanExtensionExactness
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallToBigTopos
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.Tags.StacksAttribute

/-!
# Change of topology from fppf to étale, and the resulting push-pull squares

The underlying category of a chosen big fppf site carries a second topology, the one generated
by its bounded étale coverings. Restriction along the identity functor of a slice is then a
morphism of topoi from the big fppf topos to the big étale topos, and composing with the
projection to the small étale topos gives a morphism to the latter. Both comparisons commute
with the morphisms induced by a morphism of the site: the two resulting squares of direct
images commute up to canonical natural isomorphism.

## Main definitions

* `AlgebraicGeometry.associatedBigEtaleSite` — the same category of schemes as a chosen big
  fppf site, with its bounded étale coverings.

## Main results

* `AlgebraicGeometry.bigEtaleOverTopology_le_fppfOverTopology` — étale coverings of a slice are
  fppf coverings, which is what makes restriction continuous, and
  `AlgebraicGeometry.fppfToBigEtale_pushforwardIso` identifies the direct image of the
  change-of-topology morphism with that restriction.

## Implementation notes

The associated étale site has the same cutoff, covering bound and covering ordinal as the
given fppf site, and no prescribed initial coverings. Commutativity of a square of geometric
morphisms is expressed by a natural isomorphism of the direct-image functors. The comparison
to the small site is defined as the stated composite, so its factorization through the big
étale topos holds definitionally and the second square reduces to the first together with the
commuting square for small étale base change.

## References

* [Stacks Project, Tag 0DDM](https://stacks.math.columbia.edu/tag/0DDM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry

/-- An fppf covering which is étale is the same thing as a bounded étale covering. -/
public theorem etaleBounded_eq_fppfEtaleBounded
    (B : BigFppfSite.{u}) (E : Covering B.Schemes) :
    (B.IsCovering E ∧ IsEtaleCovering E) ↔
      CovBounded (IsEtaleCovering (κ := B.cutoff)) B.coveringBound E := by
  refine ⟨fun ⟨⟨_, hbound⟩, hetale⟩ => ⟨hetale, hbound⟩, fun ⟨hetale, hbound⟩ => ?_⟩
  refine ⟨⟨?_, hbound⟩, hetale⟩
  change E.2.presieve₀ ∈
    Scheme.fppfPrecoverage.comap (schemeBelowInclusion B.cutoff) E.1
  rw [Precoverage.mem_comap_iff, ← PreZeroHypercover.presieve₀_map]
  change (E.2.map (schemeBelowInclusion B.cutoff)).presieve₀ ∈
    Scheme.etalePrecoverage ((schemeBelowInclusion B.cutoff).obj E.1) at hetale
  exact Scheme.etalePrecoverage_le_fppfPrecoverage _ hetale

/-- The étale site on the underlying category of a chosen big fppf site. -/
public abbrev associatedBigEtaleSite
    (B : BigFppfSite.{u}) : BigEtaleSite.{u} := by
  let Cov₀ : Set.{u + 2} (Covering.{u + 1, u, u + 1} B.Schemes) := ∅
  have hpred : (fun E : Covering B.Schemes => B.IsCovering E ∧ IsEtaleCovering E) =
      CovBounded (IsEtaleCovering (κ := B.cutoff)) B.coveringBound :=
    funext fun E ↦ propext (etaleBounded_eq_fppfEtaleBounded B E)
  have hsite : IsSite (CovBounded (IsEtaleCovering (κ := B.cutoff)) B.coveringBound) := by
    rw [← hpred]
    exact etaleCovering_isSite B
  have hrep : ∀ E : Covering B.Schemes,
      IsEtaleCovering E →
        ∃ E' : Covering B.Schemes,
          CovBounded (IsEtaleCovering (κ := B.cutoff))
            B.coveringBound E' ∧ Covering.CombEquiv E E' := by
    intro E hE
    obtain ⟨E', hE', hEq⟩ := etaleCovering_has_representative B E hE
    exact ⟨E', (etaleBounded_eq_fppfEtaleBounded B E').mp hE', hEq⟩
  letI : Small.{u + 1} Cov₀ := inferInstance
  letI : Small.{u} (∅ : Set Scheme.{u}) := inferInstance
  exact {
    S₀ := ∅
    small_S₀ := inferInstance
    cutoff := B.cutoff
    isBigSchemeCutoff := B.isBigSchemeCutoff
    mem_cutoff_of_mem := by simp
    initialCoverings := Cov₀
    small_initialCoverings := inferInstance
    initial_objects_mem := by simp [Cov₀]
    initialCoverings_etale := by simp [Cov₀]
    coveringBound := B.coveringBound
    coveringOrdinal := B.coveringOrdinal
    coveringOrdinal_isSuccLimit := B.coveringOrdinal_isSuccLimit
    initialCoverings_bounded := by simp [Cov₀]
    coverings_isSite := hsite
    exists_covering_rep := hrep
  }

/-- Every covering for the associated étale topology is an fppf covering. -/
public theorem associatedEtaleTopology_le_fppfTopology
    (B : BigFppfSite.{u}) :
    (associatedBigEtaleSite B).topology ≤ B.topology :=
  Precoverage.toGrothendieck_mono fun X _ ⟨E, hR, hE⟩ ↦
    ⟨E, hR, ((etaleBounded_eq_fppfEtaleBounded B ⟨X, E⟩).mpr hE).1⟩

/-- The big-site comparison from fppf to étale is induced by the identity
functor on the common slice category. -/
@[stacks 0DDM "étale coverings are fppf on the slice"]
public theorem bigEtaleOverTopology_le_fppfOverTopology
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

/-- Restriction along the identity on the common slice takes fppf sheaves to
étale sheaves. -/
public instance changeOfTopology_isContinuous
    (B : BigFppfSite.{u}) (X : B.Schemes) :
    (𝟭 (Over X)).IsContinuous
      (BigEtaleOver.topology (associatedBigEtaleSite B) X.1 X.2)
      (B.topology.over X) :=
  let J := BigEtaleOver.topology (associatedBigEtaleSite B) X.1 X.2
  let h := bigEtaleOverTopology_le_fppfOverTopology B X
  { op_comp_isSheaf_of_types := fun G => by
      change Presieve.IsSheaf J G.obj
      exact (isSheaf_iff_isSheaf_of_type _ _).1 (G.property.of_le h) }

end AlgebraicGeometry
