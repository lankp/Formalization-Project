/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/BigSites/ZariskiLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.AffineCreatesPullbacks
public import SchemeTheory.TopologiesOnSchemes.ZariskiTopology.Sites

/-!
# Fibre products in the big Zariski site

A big Zariski site has fibre products, and the inclusion into schemes preserves them: a fibre
product of schemes below the cutoff is below the cutoff. For the big site over a scheme, a slice
category, these are results of Mathlib.

## Main results

* `AlgebraicGeometry.hasPullbacks_bigZariskiSite`: fibre products exist.
* `AlgebraicGeometry.preservesPullbacks_bigZariskiSiteInclusion`: the inclusion preserves them.

## References

* [Stacks Project, Tag 020V](https://stacks.math.columbia.edu/tag/020V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry

variable (B : BigZariskiSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

private noncomputable instance createsPullbacks_bigZariskiSite :
    CreatesLimitsOfShape WalkingCospan B.inclusion where
  CreatesLimit := fun {F} ↦ by
    let D := F ⋙ B.inclusion
    let t := pullback.cone (D.map WalkingCospan.Hom.inl) (D.map WalkingCospan.Hom.inr)
    exact createsLimitFullSubcategoryInclusion' F
      ((IsLimit.postcomposeInvEquiv (diagramIsoCospan D) t).symm (limit.isLimit _))
      (Scheme.size_pullback_lt _ _ (F.obj .left).property (F.obj .right).property)

/-- A big Zariski site has fibre products. -/
@[stacks 020V "fibre products in the big Zariski site"]
instance hasPullbacks_bigZariskiSite : HasPullbacks B.Schemes :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape B.inclusion

add_to_stacks 020V "fibre products in the big Zariski slice"
  CategoryTheory.Over.instHasPullbacks

/-- The inclusion of a big Zariski site into schemes preserves fibre products. -/
@[stacks 020V "preservation by the big Zariski site inclusion"]
instance preservesPullbacks_bigZariskiSiteInclusion :
    PreservesLimitsOfShape WalkingCospan B.inclusion := inferInstance

add_to_stacks 020V "preservation by the big Zariski slice forgetful functor"
  CategoryTheory.Over.preservesLimitsOfShape_forget_of_isConnected
add_to_sga "4 IV 5.10" "more general"
  CategoryTheory.Over.preservesLimitsOfShape_forget_of_isConnected
add_to_sga "4 IV 5.3" "partial" CategoryTheory.Over.preservesLimitsOfShape_forget_of_isConnected

add_to_stacks 020V "preservation under composition for the big Zariski slice functor"
  CategoryTheory.Limits.comp_preservesLimitsOfShape

add_to_stacks 020V "the final object of the big Zariski slice"
  CategoryTheory.Over.mkIdTerminal

end AlgebraicGeometry
