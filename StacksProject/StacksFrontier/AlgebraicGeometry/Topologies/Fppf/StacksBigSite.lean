/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Precoverage
public import StacksFrontier.AlgebraicGeometry.Topologies.StacksBigSiteOfCutoff

/-!
# A big fppf site of Stacks 021R equivalent to a size-bounded big fppf site

A size-bounded big fppf site `B : AlgebraicGeometry.BigFppfSite` has as underlying category the
class `SchemeBelow B.cutoff` of all schemes of size below its cutoff, and as coverings a class of
fppf coverings. This file constructs from `B` a big fppf site of Stacks 021R,
`AlgebraicGeometry.BigFppfSite.toStacksBigFppfSite`, whose underlying category is the full
subcategory on a set of schemes of size below `B.cutoff` containing the initial schemes of `B` and
meeting every isomorphism class of schemes of size below `B.cutoff`, and whose coverings are a set
of fppf coverings as in Stacks 000X. The inclusion of its underlying category into `B.Schemes` is
an equivalence, `AlgebraicGeometry.BigFppfSite.stacksBigFppfSiteEquivalence`, under which the
coverings correspond: a family of the Stacks site is combinatorially equivalent to one of its
coverings if and only if its image is combinatorially equivalent to a covering of `B`
(`AlgebraicGeometry.BigFppfSite.exists_mem_Cov_combEquiv_iff`). Both conditions say that the
family is an fppf covering.

## Main definitions

* `AlgebraicGeometry.BigFppfSite.stacksSchemes`: the set of schemes underlying it, a category
  as in Stacks 000J (`AlgebraicGeometry.BigFppfSite.isBigSchemeCategory_stacksSchemes`).
* `AlgebraicGeometry.BigFppfSite.toStacksBigFppfSite`: the big fppf site of Stacks 021R.
* `AlgebraicGeometry.BigFppfSite.stacksBigFppfSiteEquivalence`: the equivalence of its
  underlying category with that of `B`.

## Main results

* `AlgebraicGeometry.BigFppfSite.isFppfCovering_iff_isCoveringIn`: the fppf coverings of `B` as
  coverings of the fppf precoverage.
* `AlgebraicGeometry.BigFppfSite.exists_isCovering_combEquiv_iff`: a family of `B` is
  combinatorially equivalent to a covering of `B` exactly when it is an fppf covering.
* `AlgebraicGeometry.BigFppfSite.exists_mem_Cov_combEquiv_iff`: the coverings of the two sites
  correspond under the equivalence.
* `AlgebraicGeometry.StacksBigFppfSite.nonempty`: big fppf sites of Stacks 021R exist.

## References

* [Stacks Project, Tag 000J](https://stacks.math.columbia.edu/tag/000J)
* [Stacks Project, Tag 000X](https://stacks.math.columbia.edu/tag/000X)
* [Stacks Project, Tag 021R](https://stacks.math.columbia.edu/tag/021R)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace BigFppfSite

variable (B : BigFppfSite.{u})

/-- The set of schemes underlying the big fppf site of Stacks 021R attached to a size-bounded
big fppf site `B`: schemes of size below `B.cutoff`, containing the initial schemes of `B` and
meeting every isomorphism class of schemes of size below `B.cutoff`. -/
public noncomputable abbrev stacksSchemes : ObjectProperty Scheme.{u} :=
  cutoffRepresentatives B.initialSchemes B.initialSchemes_mem

/-- The set of schemes underlying the big fppf site of Stacks 021R attached to `B` satisfies the
conditions of Stacks 000J starting with the initial schemes of `B`. -/
public theorem isBigSchemeCategory_stacksSchemes :
    IsBigSchemeCategory B.initialSchemes B.stacksSchemes :=
  isBigSchemeCategory_cutoffRepresentatives _ _ B.isBigSchemeCutoff

/-- The underlying category of the big fppf site of Stacks 021R attached to `B` has fibre
products. -/
public instance : HasPullbacks B.stacksSchemes.FullSubcategory :=
  B.isBigSchemeCategory_stacksSchemes.hasPullbacks

/-- The fibre products of the underlying category of the big fppf site of Stacks 021R attached
to `B` are fibre products of schemes. -/
public instance : PreservesLimitsOfShape WalkingCospan B.stacksSchemes.ι :=
  B.isBigSchemeCategory_stacksSchemes.preservesPullbacks

/-- **Stacks 021R.** The big fppf site of Stacks 021R attached to a size-bounded big fppf site `B`:
as initial data the initial schemes `S₀` of `B` and no initial coverings; as underlying category the
full subcategory on a set of schemes of size below the cutoff of `B` containing `S₀` and meeting
every isomorphism class, which is a category as in Stacks 000J starting with `S₀`; and as coverings
the set of fppf coverings of Stacks 000X, `AlgebraicGeometry.cutoffCoverings`. -/
public noncomputable def toStacksBigFppfSite : StacksBigFppfSite.{u} where
  S₀ := B.initialSchemes
  small_S₀ := B.initialSchemes_small
  Cov₀ := ∅
  small_Cov₀ := inferInstance
  fppf_of_mem_Cov₀ := by simp
  mem_S₀_of_mem_Cov₀ := by simp
  Sch := B.stacksSchemes
  isBigSchemeCategory := B.isBigSchemeCategory_stacksSchemes
  Cov := cutoffCoverings Scheme.fppfPrecoverage B.stacksSchemes
  small_Cov := small_cutoffCoverings _ _
  fppf_of_mem_Cov := fun _ h => isCoveringIn_of_mem_cutoffCoverings h
  exists_mem_Cov_of_mem_Cov₀ := by simp
  isSite := isSite_cutoffCoverings _ _
  exists_combEquiv := fun _ h => exists_mem_cutoffCoverings_combEquiv h

/-- The underlying set of schemes of the big fppf site of Stacks 021R attached to `B`. -/
@[simp]
public theorem toStacksBigFppfSite_Sch : B.toStacksBigFppfSite.Sch = B.stacksSchemes :=
  rfl

/-- The initial schemes of the big fppf site of Stacks 021R attached to `B` are those of `B`. -/
@[simp]
public theorem toStacksBigFppfSite_S₀ : B.toStacksBigFppfSite.S₀ = B.initialSchemes :=
  rfl

/-- **The big fppf site of Stacks 021R attached to `B` is equivalent to `B`.** The inclusion of
its underlying category into the underlying category of `B` is an equivalence of categories. -/
public noncomputable def stacksBigFppfSiteEquivalence :
    B.toStacksBigFppfSite.Sch.FullSubcategory ≌ B.Schemes :=
  cutoffRepresentativesEquivalence B.initialSchemes B.initialSchemes_mem

/-- The functor of the equivalence of the big fppf site of Stacks 021R attached to `B` with `B`
is the inclusion. -/
@[simp]
public theorem stacksBigFppfSiteEquivalence_functor :
    B.stacksBigFppfSiteEquivalence.functor =
      cutoffRepresentativesInclusion B.initialSchemes B.initialSchemes_mem :=
  rfl

/-- A family of `B` is an fppf covering exactly when its image in the category of schemes is a
covering of the fppf precoverage. -/
public theorem isFppfCovering_iff_isCoveringIn (𝒲 : Covering B.Schemes) :
    IsFppfCovering 𝒲 ↔ IsCoveringIn Scheme.fppfPrecoverage (schemeSizeBelow B.cutoff) 𝒲 :=
  (isCoveringIn_iff_mem_comap 𝒲).symm

/-- A family of `B` is combinatorially equivalent (Stacks 00VU (1)) to a covering of `B` exactly
when it is an fppf covering. -/
public theorem exists_isCovering_combEquiv_iff (𝒲 : Covering B.Schemes) :
    (∃ 𝒲' : Covering B.Schemes, B.IsCovering 𝒲' ∧ Covering.CombEquiv 𝒲 𝒲') ↔
      IsFppfCovering 𝒲 := by
  refine ⟨fun ⟨𝒲', h𝒲', h⟩ => ?_, B.fppf_has_representative 𝒲⟩
  have h𝒲' := (isFppfCovering_iff_isCoveringIn B 𝒲').1 h𝒲'.1
  exact (isFppfCovering_iff_isCoveringIn B 𝒲).2 (IsCoveringIn.of_combEquiv h.symm h𝒲')

/-- **The coverings of the big fppf site of Stacks 021R attached to `B` and of `B` correspond.**
A family of the underlying category of the Stacks site is combinatorially equivalent to a covering
of the Stacks site if and only if its image under the equivalence with `B`, its index set lifted
to the universe of the families of `B`, is combinatorially equivalent to a covering of `B`. Both
say that the family is an fppf covering. -/
public theorem exists_mem_Cov_combEquiv_iff
    (𝒰 : Covering.{u + 1, u, u} B.toStacksBigFppfSite.Sch.FullSubcategory) :
    (∃ 𝒱 ∈ B.toStacksBigFppfSite.Cov, Covering.CombEquiv 𝒰 𝒱) ↔
      ∃ 𝒲 : Covering B.Schemes, B.IsCovering 𝒲 ∧
        Covering.CombEquiv (liftCovering B.initialSchemes B.initialSchemes_mem 𝒰) 𝒲 := by
  rw [B.exists_isCovering_combEquiv_iff, isFppfCovering_iff_isCoveringIn]
  exact (exists_mem_cutoffCoverings_combEquiv_iff 𝒰).trans
    (isCoveringIn_liftCovering_iff B.initialSchemes B.initialSchemes_mem _ 𝒰).symm

end BigFppfSite

/-- Big fppf sites of Stacks 021R exist: the one attached to a size-bounded big fppf site. -/
public instance StacksBigFppfSite.nonempty : Nonempty StacksBigFppfSite.{u} :=
  ⟨(BigFppfSite.exists_containing (∅ : Set Scheme.{u})).choose.toStacksBigFppfSite⟩

end AlgebraicGeometry
