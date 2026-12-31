/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/RingedToposSiteHomOfRingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.LocalizationRingedSites.Morphism
public import Preliminaries.ModulesOnSites.RingedToposHom

/-!
# The morphism of ringed topoi of a morphism of ringed sites

## Main definitions

* `AlgebraicGeometry.RingedSite.Hom.toRingedToposSiteHom`: the morphism of ringed topoi of a
  morphism of ringed sites, given by the same functor and the same structure map.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 03AD](https://stacks.math.columbia.edu/tag/03AD)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSite

variable {X Y Z : RingedSite.{u, u, u}}

/-- The morphism of ringed topoi of a morphism of ringed sites. -/
def Hom.toRingedToposSiteHom (f : RingedSite.Hom X Y) :
    AlgebraicGeometry.RingedToposSiteHom (ringedTopos X) (ringedTopos Y) where
  u := f.u
  isContinuous := f.isMorphismOfSites.isContinuous
  fSharp := f.fsharp

/-- The functor of `f.toRingedToposSiteHom` is that of `f`. -/
@[simp]
theorem Hom.toRingedToposSiteHom_u (f : RingedSite.Hom X Y) :
    f.toRingedToposSiteHom.u = f.u :=
  rfl

/-- The structure map of `f.toRingedToposSiteHom` is that of `f`. -/
@[simp]
theorem Hom.toRingedToposSiteHom_fSharp (f : RingedSite.Hom X Y) :
    f.toRingedToposSiteHom.fSharp = f.fsharp :=
  rfl

/-- The functor of `f.toRingedToposSiteHom` is a morphism of sites. -/
theorem Hom.isMorphismOfSites_toRingedToposSiteHom (f : RingedSite.Hom X Y) :
    f.toRingedToposSiteHom.u.IsMorphismOfSites (ringedTopos Y).J (ringedTopos X).J :=
  f.isMorphismOfSites

attribute [local instance] hasSheafCompose_forget₂_ringCat

/-- The pushforward of sheaves of modules along a morphism of ringed sites is additive. -/
theorem Hom.pushforwardTopos_additive (f : RingedSite.Hom X Y) :
    f.toRingedToposSiteHom.pushforwardTopos.Additive :=
  AlgebraicGeometry.RingedToposSiteHom.pushforwardTopos_additive.{u} _

end AlgebraicGeometry.RingedSite

end
