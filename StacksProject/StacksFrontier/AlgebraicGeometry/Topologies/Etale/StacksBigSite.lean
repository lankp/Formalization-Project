/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.AlgebraicGeometry.Topologies.ChangeOfSites.ChosenEtaleSite
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
public import StacksFrontier.AlgebraicGeometry.Topologies.StacksBigSiteOfCutoff

/-!
# A big étale site of Stacks 021A equivalent to a size-bounded big étale site

A size-bounded big étale site `B : AlgebraicGeometry.BigEtaleSite` has as underlying category the
class `SchemeBelow B.cutoff` of all schemes of size below its cutoff, and as coverings a class of
étale coverings. This file constructs from `B` a big étale site of Stacks 021A,
`AlgebraicGeometry.BigEtaleSite.toStacksBigEtaleSite`, whose underlying category is the full
subcategory on a set of schemes of size below `B.cutoff` containing the initial schemes of `B` and
meeting every isomorphism class of schemes of size below `B.cutoff`, and whose coverings are a set
of étale coverings as in Stacks 000X. The inclusion of its underlying category into `B.Scheme` is
an equivalence, `AlgebraicGeometry.BigEtaleSite.stacksBigEtaleSiteEquivalence`, under which the
coverings correspond: a family of the Stacks site is combinatorially equivalent to one of its
coverings if and only if its image is combinatorially equivalent to a covering of `B`
(`AlgebraicGeometry.BigEtaleSite.exists_mem_Cov_combEquiv_iff`). Both conditions say that the
family is an étale covering.

## Main definitions

* `AlgebraicGeometry.BigEtaleSite.stacksSchemes`: the set of schemes underlying it, a category
  as in Stacks 000J (`AlgebraicGeometry.BigEtaleSite.isBigSchemeCategory_stacksSchemes`).
* `AlgebraicGeometry.BigEtaleSite.toStacksBigEtaleSite`: the big étale site of Stacks 021A.
* `AlgebraicGeometry.BigEtaleSite.stacksBigEtaleSiteEquivalence`: the equivalence of its
  underlying category with that of `B`.

## Main results

* `AlgebraicGeometry.isEtaleCoveringIn_of_mem_cutoffCoverings`,
  `AlgebraicGeometry.exists_mem_cutoffCoverings_etale_combEquiv_iff`: the coverings of Stacks 000X
  for the étale precoverage are the étale coverings up to combinatorial equivalence.
* `AlgebraicGeometry.BigEtaleSite.exists_isCovering_combEquiv_iff`: a family of `B` is
  combinatorially equivalent to a covering of `B` exactly when it is an étale covering.
* `AlgebraicGeometry.BigEtaleSite.exists_mem_Cov_combEquiv_iff`: the coverings of the two sites
  correspond under the equivalence.
* `AlgebraicGeometry.StacksBigEtaleSite.nonempty`: big étale sites of Stacks 021A exist.

## References

* [Stacks Project, Tag 000J](https://stacks.math.columbia.edu/tag/000J)
* [Stacks Project, Tag 000X](https://stacks.math.columbia.edu/tag/000X)
* [Stacks Project, Tag 021A](https://stacks.math.columbia.edu/tag/021A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The étale precoverage of schemes contains the isomorphisms and is stable under composition and
base change. -/
private theorem schemeEtalePrecoverage_hasIsos_and_isStable :
    Scheme.etalePrecoverage.{u}.HasIsos ∧ Scheme.etalePrecoverage.{u}.IsStableUnderComposition ∧
      Scheme.etalePrecoverage.{u}.IsStableUnderBaseChange :=
  have : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) :=
    (inferInstance : MorphismProperty.IsMultiplicative @Etale).toIsStableUnderComposition
  ⟨⟨fun f _ ↦ Scheme.etalePretopology.has_isos f⟩,
    schemePrecoverage_stableUnderComposition @Etale,
    schemePrecoverage_stableUnderBaseChange @Etale⟩

/-- Every covering of Stacks 000X for the étale precoverage is an étale covering. -/
public theorem isEtaleCoveringIn_of_mem_cutoffCoverings {Sch : ObjectProperty Scheme.{u}}
    [Small.{u} Sch.FullSubcategory] [HasPullbacks Sch.FullSubcategory]
    [PreservesLimitsOfShape WalkingCospan Sch.ι] {𝒰 : Covering.{u + 1, u, u} Sch.FullSubcategory}
    (h : 𝒰 ∈ cutoffCoverings Scheme.etalePrecoverage Sch) : IsEtaleCoveringIn Sch 𝒰 :=
  have ⟨_, _, _⟩ := schemeEtalePrecoverage_hasIsos_and_isStable.{u}
  isCoveringIn_of_mem_cutoffCoverings h

/-- A family is combinatorially equivalent to a covering of Stacks 000X for the étale
precoverage exactly when it is an étale covering. -/
public theorem exists_mem_cutoffCoverings_etale_combEquiv_iff {Sch : ObjectProperty Scheme.{u}}
    [Small.{u} Sch.FullSubcategory] [HasPullbacks Sch.FullSubcategory]
    [PreservesLimitsOfShape WalkingCospan Sch.ι] (𝒰 : Covering.{u + 1, u, u} Sch.FullSubcategory) :
    (∃ 𝒱 ∈ cutoffCoverings Scheme.etalePrecoverage Sch, Covering.CombEquiv 𝒰 𝒱) ↔
      IsEtaleCoveringIn Sch 𝒰 :=
  have ⟨_, _, _⟩ := schemeEtalePrecoverage_hasIsos_and_isStable.{u}
  exists_mem_cutoffCoverings_combEquiv_iff 𝒰

namespace BigEtaleSite

variable (B : BigEtaleSite.{u})

/-- The set of schemes underlying the big étale site of Stacks 021A attached to a size-bounded
big étale site `B`: schemes of size below `B.cutoff`, containing the initial schemes of `B` and
meeting every isomorphism class of schemes of size below `B.cutoff`. -/
public noncomputable abbrev stacksSchemes : ObjectProperty AlgebraicGeometry.Scheme.{u} :=
  cutoffRepresentatives B.S₀ B.mem_cutoff_of_mem

/-- The set of schemes underlying the big étale site of Stacks 021A attached to `B` satisfies the
conditions of Stacks 000J starting with the initial schemes of `B`. -/
public theorem isBigSchemeCategory_stacksSchemes : IsBigSchemeCategory B.S₀ B.stacksSchemes :=
  isBigSchemeCategory_cutoffRepresentatives _ _ B.isBigSchemeCutoff

/-- The underlying category of the big étale site of Stacks 021A attached to `B` has fibre
products. -/
public instance : HasPullbacks B.stacksSchemes.FullSubcategory :=
  B.isBigSchemeCategory_stacksSchemes.hasPullbacks

/-- The fibre products of the underlying category of the big étale site of Stacks 021A attached
to `B` are fibre products of schemes. -/
public instance : PreservesLimitsOfShape WalkingCospan B.stacksSchemes.ι :=
  B.isBigSchemeCategory_stacksSchemes.preservesPullbacks

/-- **Stacks 021A.** The big étale site of Stacks 021A attached to a size-bounded big étale site
`B`: as initial data the initial schemes `S₀` of `B` and no initial coverings; as underlying
category the full subcategory on a set of schemes of size below the cutoff of `B` containing `S₀`
and meeting every isomorphism class, which is a category as in Stacks 000J starting with `S₀`; and
as coverings the set of étale coverings of Stacks 000X, `AlgebraicGeometry.cutoffCoverings`. -/
public noncomputable def toStacksBigEtaleSite : StacksBigEtaleSite.{u} where
  S₀ := B.S₀
  small_S₀ := B.small_S₀
  Cov₀ := ∅
  small_Cov₀ := inferInstance
  etale_of_mem_Cov₀ := by simp
  mem_S₀_of_mem_Cov₀ := by simp
  Sch := B.stacksSchemes
  isBigSchemeCategory := B.isBigSchemeCategory_stacksSchemes
  Cov := cutoffCoverings Scheme.etalePrecoverage B.stacksSchemes
  small_Cov := small_cutoffCoverings _ _
  etale_of_mem_Cov := fun _ h => isEtaleCoveringIn_of_mem_cutoffCoverings h
  exists_mem_Cov_of_mem_Cov₀ := by simp
  isSite := isSite_cutoffCoverings _ _
  exists_combEquiv := fun _ h => exists_mem_cutoffCoverings_combEquiv h

/-- The underlying set of schemes of the big étale site of Stacks 021A attached to `B`. -/
@[simp]
public theorem toStacksBigEtaleSite_Sch : B.toStacksBigEtaleSite.Sch = B.stacksSchemes :=
  rfl

/-- The initial schemes of the big étale site of Stacks 021A attached to `B` are those of `B`. -/
@[simp]
public theorem toStacksBigEtaleSite_S₀ : B.toStacksBigEtaleSite.S₀ = B.S₀ :=
  rfl

/-- **The big étale site of Stacks 021A attached to `B` is equivalent to `B`.** The inclusion of
its underlying category into the underlying category of `B` is an equivalence of categories. -/
public noncomputable def stacksBigEtaleSiteEquivalence :
    B.toStacksBigEtaleSite.Sch.FullSubcategory ≌ B.Scheme :=
  cutoffRepresentativesEquivalence B.S₀ B.mem_cutoff_of_mem

/-- The functor of the equivalence of the big étale site of Stacks 021A attached to `B` with `B`
is the inclusion. -/
@[simp]
public theorem stacksBigEtaleSiteEquivalence_functor :
    B.stacksBigEtaleSiteEquivalence.functor =
      cutoffRepresentativesInclusion B.S₀ B.mem_cutoff_of_mem :=
  rfl

/-- A family of `B` is combinatorially equivalent (Stacks 00VU (1)) to a covering of `B` exactly
when it is an étale covering. -/
public theorem exists_isCovering_combEquiv_iff (𝒲 : Covering B.Scheme) :
    (∃ 𝒲' : Covering B.Scheme, B.IsCovering 𝒲' ∧ Covering.CombEquiv 𝒲 𝒲') ↔
      IsEtaleCovering 𝒲 :=
  ⟨fun ⟨_, h𝒲', h⟩ => IsCoveringIn.of_combEquiv h.symm h𝒲'.etale,
    B.exists_covering_rep 𝒲⟩

/-- **The coverings of the big étale site of Stacks 021A attached to `B` and of `B` correspond.**
A family of the underlying category of the Stacks site is combinatorially equivalent to a covering
of the Stacks site if and only if its image under the equivalence with `B`, its index set lifted
to the universe of the families of `B`, is combinatorially equivalent to a covering of `B`. Both
say that the family is an étale covering. -/
public theorem exists_mem_Cov_combEquiv_iff
    (𝒰 : Covering.{u + 1, u, u} B.toStacksBigEtaleSite.Sch.FullSubcategory) :
    (∃ 𝒱 ∈ B.toStacksBigEtaleSite.Cov, Covering.CombEquiv 𝒰 𝒱) ↔
      ∃ 𝒲 : Covering B.Scheme,
        B.IsCovering 𝒲 ∧ Covering.CombEquiv (liftCovering B.S₀ B.mem_cutoff_of_mem 𝒰) 𝒲 := by
  rw [B.exists_isCovering_combEquiv_iff]
  exact (exists_mem_cutoffCoverings_etale_combEquiv_iff 𝒰).trans
    (isCoveringIn_liftCovering_iff B.S₀ B.mem_cutoff_of_mem _ 𝒰).symm

end BigEtaleSite

/-- Big étale sites of Stacks 021A exist: the one attached to a size-bounded big étale site. -/
public instance StacksBigEtaleSite.nonempty : Nonempty StacksBigEtaleSite.{u} :=
  ⟨(BigEtaleSite.ofSet ∅).toStacksBigEtaleSite⟩

end AlgebraicGeometry
