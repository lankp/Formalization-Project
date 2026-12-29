/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProEtale/Site/Big.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Preliminaries.Tags.StacksAttribute

/-!
# Big pro-étale sites

This file develops a cardinal-cutoff model of a big pro-étale site: the full subcategory of all
schemes whose size lies below a suitable cardinal, with the pro-étale covering families whose
index sets are bounded by a second cardinal. Neither the objects nor the coverings of this model
form a set; the big pro-étale site of Stacks 098G, built on a set of schemes as in Stacks 000J and
a set of coverings as in Stacks 000X, is `AlgebraicGeometry.ProEtale.SetBigProetaleSite` in
`StacksFrontier.AlgebraicGeometry.ProEtale.Site.BigSet`.

## Main definitions

* `AlgebraicGeometry.ProEtale.BigProetaleSite` is a cardinal-cutoff model of a big pro-étale
  site, on which the pro-étale sheaf theory of this library is developed. The big pro-étale site
  of Stacks 098G itself is `AlgebraicGeometry.ProEtale.SetBigProetaleSite`, in
  `StacksFrontier.AlgebraicGeometry.ProEtale.Site.BigSet`.

## References

* [Stacks Project, Tag 098G](https://stacks.math.columbia.edu/tag/098G), whose definition is
  formalized in `StacksFrontier.AlgebraicGeometry.ProEtale.Site.BigSet`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u v

namespace AlgebraicGeometry.ProEtale

/-- The property cutting out the full subcategory of schemes below `k`. -/
abbrev boundedSchemeProperty (k : Cardinal.{u}) : ObjectProperty Scheme.{u} :=
  fun X ↦ X.size < k

/-- Having size below `k` is invariant under isomorphism of schemes. -/
instance (k : Cardinal.{u}) : (boundedSchemeProperty k).IsClosedUnderIsomorphisms where
  of_iso {X Y} e h := by
    change X.size < k at h
    change Y.size < k
    rwa [← AlgebraicGeometry.Scheme.size_congr e]

/-- The schemes of size below `k` are closed under fibre products. -/
instance (k : Cardinal.{u}) :
    (boundedSchemeProperty k).IsClosedUnderLimitsOfShape WalkingCospan :=
  .mk' (by
    rintro _ ⟨F, hF⟩
    change (limit F).size < k
    rw [AlgebraicGeometry.Scheme.size_congr (HasLimit.isoOfNatIso (diagramIsoCospan F))]
    exact AlgebraicGeometry.Scheme.size_pullback_lt _ _ (hF .left) (hF .right))

end AlgebraicGeometry.ProEtale
