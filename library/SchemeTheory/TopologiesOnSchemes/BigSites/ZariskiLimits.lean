/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/BigSites/ZariskiLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import SchemeTheory.TopologiesOnSchemes.AffineCreatesPullbacks
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.TopologiesOnSchemes.ZariskiTopology.Sites

/-!
# Fibre products and final objects in the Zariski sites

Let `B` be a big Zariski site containing a scheme `S`. The underlying category of `B`, the
big and small Zariski categories over `S`, and their affine full subcategories all admit
fibre products, and the canonical functors from them to schemes preserve fibre products. The
big and small Zariski categories over `S` also have `S / S` as a final object.

Having fibre products is what lets the base-change axiom of a site be stated with honest
fibre products, and the final object is what gives the terminal sheaf.

## Main results

* The `hasPullbacks_*` instances give fibre products in the categories for which this is not
  already supplied by the general theory of slice categories.
* The `preservesPullbacks_*` instances say that the relevant canonical functors preserve
  fibre products, and `AlgebraicGeometry.preservesTerminal_smallZariskiInclusion` says that
  the inclusion of the small Zariski category preserves the final object.

## Implementation notes

The big Zariski category over `S` is definitionally a slice, so its fibre products, the
preservation of fibre products by its forgetful functor, and its final object are Mathlib's
general results for slice categories; those declarations are referenced directly rather than
restated.

Fibre products in the size-bounded category of `B` and in the affine full subcategories are
obtained by *creating* them: the fibre product is formed in the larger category and the
cutoff or affineness condition is checked on it — a fibre product of schemes below a cardinal
cutoff is again below it, and a fibre product of affines is affine. In the small Zariski
category the condition is instead that the structure morphism is an open immersion, which is
stable under base change and has the two-out-of-three property needed for the slice to be
closed under fibre products.

## References

* [Stacks Project, Tag 020V](https://stacks.math.columbia.edu/tag/020V)
* [Stacks Project, Tag 020Z](https://stacks.math.columbia.edu/tag/020Z)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry

variable (B : BigZariskiSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

private noncomputable instance createsPullbacks_bigZariskiSite :
    CreatesLimitsOfShape WalkingCospan B.inclusion where
  CreatesLimit := fun {F} => by
    let D := F ⋙ B.inclusion
    let t := pullback.cone (D.map WalkingCospan.Hom.inl) (D.map WalkingCospan.Hom.inr)
    exact createsLimitFullSubcategoryInclusion' F
      ((IsLimit.postcomposeInvEquiv (diagramIsoCospan D) t).symm (limit.isLimit _))
      (Scheme.size_pullback_lt _ _ (F.obj .left).property (F.obj .right).property)

/-- The underlying category of a big Zariski site has fibre products. -/
@[stacks 020V "fibre products in the big Zariski site"]
public instance hasPullbacks_bigZariskiSite : HasPullbacks B.Schemes :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape B.inclusion

add_to_stacks 020V "fibre products in the big Zariski slice"
  CategoryTheory.Over.instHasPullbacks

/-- The inclusion of a big Zariski site's underlying category into schemes preserves fibre
products. -/
@[stacks 020V "preservation by the big Zariski site inclusion"]
public instance preservesPullbacks_bigZariskiSiteInclusion :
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
