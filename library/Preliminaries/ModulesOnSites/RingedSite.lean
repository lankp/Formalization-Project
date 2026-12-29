/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/RingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Preliminaries.SitesAndSheaves.MorphismOfSites
import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Differentials

/-!
# Ringed sites

A ringed site is a site equipped with a sheaf of commutative rings, its structure sheaf. A
morphism of ringed sites consists of a morphism of the underlying sites together with a
morphism from the target structure sheaf to the direct image of the source structure sheaf.
Such morphisms compose by applying the first direct-image functor to the second structure map
and then using the canonical comparison of the composite of two direct images with the direct
image of the composite.

The structure map is stored in its direct-image form `O_Y ⟶ f_* O_X`, and a morphism of sites
`X ⟶ Y` is represented by its continuous functor from the underlying category of `Y` to that of
`X`. The structure sheaf takes values in `CommRingCat`; for every site, the sheaf condition is
preserved by the forgetful functor `forget₂ CommRingCat RingCat`.

## Main definitions

* `AlgebraicGeometry.RingedSite`: a site together with its structure sheaf of commutative
  rings.
* `AlgebraicGeometry.RingedSite.Hom`: a morphism of ringed sites.

## Main results

* `AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat`: every ringed site composes
  the sheaf condition with `forget₂ CommRingCat RingCat`.

## References

* [Stacks Project, Tag 03AD](https://stacks.math.columbia.edu/tag/03AD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry

/-- A ringed site is a category with a Grothendieck topology and a sheaf of commutative
rings. -/
@[stacks 03AD "part (1): ringed sites", sga "4 IV 11.1.1" "ringed site"]
structure RingedSite where
  /-- The underlying category. -/
  C : Type u
  /-- Morphisms in the underlying category. -/
  [category : Category.{v} C]
  /-- The Grothendieck topology on the underlying category. -/
  J : GrothendieckTopology C
  /-- The structure sheaf. -/
  O : Sheaf J CommRingCat.{w}

attribute [instance] RingedSite.category

namespace RingedSite

/-- A morphism of ringed sites. The functor `u : Y.C ⥤ X.C` represents the underlying morphism
of sites `X ⟶ Y`, and `fsharp` is its structure map in direct-image form. -/
@[stacks 03AD "part (2): morphisms of ringed sites", sga "4 IV 13.3"]
structure Hom (X Y : RingedSite.{u, u, w}) where
  /-- The functor, in the direction opposite to the represented morphism of sites. -/
  u : Y.C ⥤ X.C
  /-- The assertion that `u` defines a morphism of sites. -/
  isMorphismOfSites : u.IsMorphismOfSites Y.J X.J
  /-- The structure map `O_Y ⟶ f_* O_X`. -/
  fsharp :
    letI : u.IsContinuous Y.J X.J := isMorphismOfSites.isContinuous
    Y.O ⟶ (u.sheafPushforwardContinuous CommRingCat.{w} Y.J X.J).obj X.O

/-- The functor underlying a morphism of ringed sites is continuous. -/
instance Hom.isContinuous {X Y : RingedSite.{u, u, w}} (f : Hom X Y) :
    f.u.IsContinuous Y.J X.J := f.isMorphismOfSites.isContinuous

end RingedSite

end AlgebraicGeometry

end

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe t s u v w

namespace AlgebraicGeometry

namespace RingedSite

/-- On any site, the sheaf condition for `CommRingCat`-valued sheaves is preserved by
`forget₂ CommRingCat RingCat`. -/
theorem hasSheafCompose_forget₂_ringCat (X : RingedSite.{u, v, w}) :
    X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w}) := by
  let : PreservesLimitsOfSize.{v, max u v} (forget₂ CommRingCat.{w} RingCat.{w}) :=
    preservesLimitsOfSize_forget₂_commRingCat_ringCat
  exact hasSheafCompose_of_preservesLimitsOfSize X.J

end RingedSite

end AlgebraicGeometry

end
