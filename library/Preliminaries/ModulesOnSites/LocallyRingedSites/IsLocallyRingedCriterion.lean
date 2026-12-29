/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/IsLocallyRingedCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.LocallyRingedSites.MorphismsGeneral
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.RingTransport
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.ModuleTransport
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Preliminaries.SitesAndSheaves.InfinitaryExtensive
public import Preliminaries.ModulesOnSites.UnitsSheafInverseImage
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Localization.InverseImageComparison
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp
import Preliminaries.Tags.StacksAttribute

/-!
# A criterion for a morphism of ringed sites to be locally ringed

Let `f : X ⟶ Y` be a morphism of ringed sites at independent universes,
`AlgebraicGeometry.RingedSite.HomGeneral`.  Stacks 04HA asks for its square

```
  f⁻¹(O_Y^*) ---> O_X^*
      |             |
      v             v
  f⁻¹(O_Y)  ---> O_X
```

of units subsheaves to be cartesian.  Two results turn that into a question about one site.
Stacks 04KR, `AlgebraicGeometry.inverseImageUnitsIso`, identifies the inverse image of the units
subsheaf of `Y` with the units subsheaf of the inverse-image structure sheaf `f⁻¹O_Y`, compatibly
with the two inclusions; and the structure map of `f` is, on underlying sheaves of sets, the
forgetful image of a morphism `f⁻¹O_Y ⟶ O_X` of sheaves of *commutative rings* on the site of `X`.
So the square of `f` is, up to that identification, the units square of a morphism of sheaves of
commutative rings on one site, and `AlgebraicGeometry.RingedTopos.isPullback_unitsSquare_of_family`
applies to it.

## Main definitions

* `AlgebraicGeometry.RingedSite.HomGeneral.toRingedToposHom`: the morphism of ringed topoi
  associated to a morphism of ringed sites, as a construction rather than an existential.

## Implementation notes

`toRingedToposHom` is a construction of the morphism of ringed topoi whose existence is
`AlgebraicGeometry.RingedSite.HomGeneral.exists_associatedRingedToposHom`.  That existential has
a `HEq` as its second clause, and the morphism of ringed topoi has to be named before its
inverse-image structure map can be.

The identification of the inverse image of the underlying sheaf of sets of `O_Y` with the
underlying sheaf of sets of `f⁻¹O_Y` is `AlgebraicGeometry.inverseImageForgetIso`, which is
`Iso.refl`.  So the endpoints of `forgetRing_map_fSharpRingMap` are literally the endpoints of
`HomGeneral.fSharpSet` and no transport is needed; only the *statement* has to name them in the
spelling each side was built in.

## References

* [Stacks Project, Tag 04HA](https://stacks.math.columbia.edu/tag/04HA)
* [Stacks Project, Tag 04KR](https://stacks.math.columbia.edu/tag/04KR)
* [Stacks Project, Tag 04H9](https://stacks.math.columbia.edu/tag/04H9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPushforward DCAG.Sheaves.ToposPullback

universe t w uX vX uY vY

namespace AlgebraicGeometry.RingedSite.HomGeneral

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget CommRingCat.{w})]
  [Y.J.HasSheafCompose (forget CommRingCat.{w})]
  (f : HomGeneral X Y)

/-- **Stacks 04HA.** The morphism of ringed topoi associated to a morphism of ringed sites: the
underlying morphism of topoi is `HomGeneral.toposHom`, and the structure map is the one of `f`,
read in the direct image along that morphism of topoi rather than in the restriction along the
site functor.

The two differ by `DCAG.Sheaves.ToposPullback.restrictionCommRingIso`, which is the identity
on underlying sheaves of sets. -/
noncomputable def toRingedToposHom :
    RingedToposHom (toRingedTopos X) (toRingedTopos Y) where
  toToposHom := f.toposHom
  fSharp := f.fsharp ≫ (restrictionCommRingIso Y.J X.J f.u X.O).inv

omit [X.J.HasSheafCompose (forget CommRingCat.{w})]
  [Y.J.HasSheafCompose (forget CommRingCat.{w})] in
/-- The associated morphism of ringed topoi has the given underlying morphism of topoi. -/
@[simp]
theorem toRingedToposHom_toToposHom : f.toRingedToposHom.toToposHom = f.toposHom := rfl

end AlgebraicGeometry.RingedSite.HomGeneral

end
