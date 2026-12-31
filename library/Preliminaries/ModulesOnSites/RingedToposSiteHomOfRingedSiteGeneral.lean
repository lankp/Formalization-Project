/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/RingedToposSiteHomOfRingedSiteGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Preliminaries.ModulesOnSites.LocallyRingedSites.MorphismsGeneral
public import Preliminaries.ModulesOnSites.RingedToposHom

/-!
# The morphism of ringed topoi of a morphism of ringed sites, for independent universes

## Main definitions

* `AlgebraicGeometry.RingedSite.HomGeneral.toRingedToposSiteHom`: the morphism of ringed topoi of a
  morphism of ringed sites, given by the same functor and the same structure map.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 03AD](https://stacks.math.columbia.edu/tag/03AD)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uX vX uY vY w

namespace AlgebraicGeometry.RingedSite

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}

/-- The morphism of ringed topoi of a morphism of ringed sites. -/
def HomGeneral.toRingedToposSiteHom (f : HomGeneral X Y) :
    AlgebraicGeometry.RingedToposSiteHom (toRingedTopos X) (toRingedTopos Y) where
  u := f.u
  isContinuous := f.isMorphismOfSites.toIsContinuous
  fSharp := f.fsharp

/-- The functor of `f.toRingedToposSiteHom` is that of `f`. -/
@[simp]
theorem HomGeneral.toRingedToposSiteHom_u (f : HomGeneral X Y) :
    f.toRingedToposSiteHom.u = f.u :=
  rfl

/-- The structure map of `f.toRingedToposSiteHom` is that of `f`. -/
@[simp]
theorem HomGeneral.toRingedToposSiteHom_fSharp (f : HomGeneral X Y) :
    f.toRingedToposSiteHom.fSharp = f.fsharp :=
  rfl

end AlgebraicGeometry.RingedSite

end
