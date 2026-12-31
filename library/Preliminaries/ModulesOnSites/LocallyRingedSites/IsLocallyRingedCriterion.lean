/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/IsLocallyRingedCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Localization.InverseImageComparison
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Defs
public import Preliminaries.ModulesOnSites.LocallyRingedSites.MorphismsGeneral
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import Preliminaries.ModulesOnSites.UnitsSheafInverseImage
public import Preliminaries.SitesAndSheaves.InfinitaryExtensive
public import Preliminaries.SitesAndSheaves.QuasiCompact.LocallySurjectiveTransfer
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing

/-!
# The morphism of ringed topoi of a morphism of ringed sites

## References

* [Stacks Project, Tag 04HA](https://stacks.math.columbia.edu/tag/04HA)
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

/-- The morphism of ringed topoi of a morphism of ringed sites. -/
noncomputable def toRingedToposHom :
    RingedToposHom (toRingedTopos X) (toRingedTopos Y) where
  toToposHom := f.toposHom
  fSharp := f.fsharp ≫ (restrictionCommRingIso Y.J X.J f.u X.O).inv

omit [X.J.HasSheafCompose (forget CommRingCat.{w})]
  [Y.J.HasSheafCompose (forget CommRingCat.{w})] in
/-- The morphism of topoi of `f.toRingedToposHom` is that of `f`. -/
@[simp]
theorem toRingedToposHom_toToposHom : f.toRingedToposHom.toToposHom = f.toposHom := rfl

end AlgebraicGeometry.RingedSite.HomGeneral
