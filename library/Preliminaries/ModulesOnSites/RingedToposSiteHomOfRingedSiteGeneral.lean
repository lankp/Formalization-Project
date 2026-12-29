/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/RingedToposSiteHomOfRingedSiteGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.LocallyRingedSites.MorphismsGeneral
public import Preliminaries.ModulesOnSites.RingedToposPullbackEssentiallySmall
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A morphism of ringed sites at independent universes, read as a morphism of ringed topoi

`AlgebraicGeometry.RingedSite.Hom.toRingedToposSiteHom` reads a morphism of ringed sites as a
site-presented morphism of ringed topoi, which is the form in which the pushforward and the
pullback of sheaves of modules of Stacks 03D6, and the derived pullback of Stacks 06YY, are
available.  It is stated for `AlgebraicGeometry.RingedSite.Hom`, whose endpoints lie in
`RingedSite.{u, u, u}`, so the objects of a site, its morphisms and the sections of its
structure sheaf are forced into one universe and no site of schemes qualifies.

This file gives the same passage for `AlgebraicGeometry.RingedSite.HomGeneral`, the morphism of
ringed sites whose source and target may have different object and morphism universes, and
records the resulting pullback and pushforward of sheaves of modules.  The two structures again
carry the same two data — a functor between the underlying sites in the opposite direction and a
structure map in direct-image form — and a morphism of sites is in particular continuous, so the
passage has no content beyond its target.

## Main definitions

* `AlgebraicGeometry.RingedSite.HomGeneral.toRingedToposSiteHom`: a morphism of ringed sites at
  independent universes, read as a site-presented morphism of ringed topoi.

## Implementation notes

The site condition of `HomGeneral` is the unrestricted `IsMorphismOfSites`, which asks that the
direct image on sheaves of sets admit a left exact left adjoint; a `RingedToposSiteHom` asks only
for continuity of the functor, which `IsMorphismOfSites.toIsContinuous` supplies.  In the other
direction `AlgebraicGeometry.RingedSite.Hom.ofRingedToposSiteHom` of
`library/Preliminaries/ModulesOnSites/RingedToposModulesPullbackTopos.lean` reads a
site-presented morphism of ringed topoi whose functor is a morphism of sites as a morphism of
ringed sites; no such converse is stated here, because the two site conditions are different
predicates and the comparison between them is
`CategoryTheory.Functor.IsMorphismOfSites.toIsMorphismOfSites`, available only on a small site.

The pullback is `AlgebraicGeometry.RingedToposSiteHom.pullbackToposGeneral`, so it carries that
declaration's hypotheses: the source site essentially small and the target site locally small in
the universe `w` of the sections of the structure sheaves, together with sheafification of
abelian presheaves on the target site.  For the small étale site of a scheme those are exactly
the conditions that hold and `SmallCategory` does not.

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

/-- **Stacks 01D3 part (2) for a morphism of ringed sites at independent universes.**  A
morphism of ringed sites whose source and target may have different object and morphism
universes, read as a site-presented morphism of ringed topoi: the two structures have the same
two fields, a functor between the underlying sites in the opposite direction and a structure map
in direct-image form, and a morphism of sites is in particular continuous. -/
def HomGeneral.toRingedToposSiteHom (f : HomGeneral X Y) :
    AlgebraicGeometry.RingedToposSiteHom (toRingedTopos X) (toRingedTopos Y) where
  u := f.u
  isContinuous := f.isMorphismOfSites.toIsContinuous
  fSharp := f.fsharp

/-- The functor underlying `f.toRingedToposSiteHom` is the functor `f.u`. -/
@[simp]
theorem HomGeneral.toRingedToposSiteHom_u (f : HomGeneral X Y) :
    f.toRingedToposSiteHom.u = f.u :=
  rfl

/-- The structure map of `f.toRingedToposSiteHom` is the structure map `f.fsharp`. -/
@[simp]
theorem HomGeneral.toRingedToposSiteHom_fSharp (f : HomGeneral X Y) :
    f.toRingedToposSiteHom.fSharp = f.fsharp :=
  rfl

end AlgebraicGeometry.RingedSite

end
