/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/RingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.SitesAndSheaves.MorphismOfSites
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Ringed sites

## Main definitions

* `AlgebraicGeometry.RingedSite`: a site with a sheaf of commutative rings.
* `AlgebraicGeometry.RingedSite.Hom`: a morphism of ringed sites, that is a morphism of sites with a
  morphism from the structure sheaf of the target to the direct image of that of the source.

## References

* [Stacks Project, Tag 03AD](https://stacks.math.columbia.edu/tag/03AD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry

/-- A ringed site is a category with a Grothendieck topology and a sheaf of commutative rings. -/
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

/-- A morphism of ringed sites `X ⟶ Y`: a functor `u : Y.C ⥤ X.C` that is a morphism of sites, and a
morphism `fsharp` from the structure sheaf of `Y` to the direct image of that of `X`. -/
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

/-- The composite of a sheaf of commutative rings with the forgetful functor to rings is a sheaf. -/
theorem hasSheafCompose_forget₂_ringCat (X : RingedSite.{u, v, w}) :
    X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w}) := by
  let : PreservesLimitsOfSize.{v, max u v} (forget₂ CommRingCat.{w} RingCat.{w}) :=
    preservesLimitsOfSize_forget₂_commRingCat_ringCat
  exact hasSheafCompose_of_preservesLimitsOfSize X.J

end RingedSite

end AlgebraicGeometry

end
