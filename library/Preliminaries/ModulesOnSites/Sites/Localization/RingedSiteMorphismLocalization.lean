/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Localization/RingedSiteMorphismLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import Preliminaries.SitesAndSheaves.SlicePost.MorphismOfSitesGeneral
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.Tags.StacksAttribute

/-!
# The localization of a morphism of ringed sites

## References

* [Stacks Project, Tag 04J0](https://stacks.math.columbia.edu/tag/04J0)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSite.Hom

variable {X Y : RingedSite.{u, u, u}} (f : RingedSite.Hom X Y) (V : Y.C)

/-- The localization of a morphism of ringed sites at an object `V` of the target. -/
@[stacks 04J0 "(1): the localized morphism of ringed sites, with its canonical structure map
  `(f')♯ = j_V^{-1}(f♯)`"]
noncomputable def localized :
    RingedSite.Hom (X.over (f.u.obj V)) (Y.over V) where
  u := Over.post (X := V) f.u
  isMorphismOfSites := Functor.isMorphismOfSites_overPost_of_isMorphismOfSites Y.J X.J f.u V
    f.isMorphismOfSites
  fsharp := (Y.J.overPullback CommRingCat.{u} V).map f.fsharp

/-- The functor of `f.localized V` is that of `f` on the objects over `V`. -/
@[simp]
theorem localized_u : (f.localized V).u = Over.post (X := V) f.u := rfl

/-- The structure map of `f.localized V` is the restriction of that of `f` to the objects over `V`.
-/
@[simp]
theorem localized_fsharp :
    (f.localized V).fsharp = (Y.J.overPullback CommRingCat.{u} V).map f.fsharp := rfl

end AlgebraicGeometry.RingedSite.Hom
