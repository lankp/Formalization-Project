/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/LocalizationRingedSites/Morphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
import Preliminaries.Tags.StacksAttribute

/-!
# The localization morphism of a ringed site, as a morphism of ringed topoi

Let `(C, O)` be a ringed site and `U` an object of `C`. Stacks 04IX localizes `(C, O)` at `U`
to the ringed site `(C/U, O|_U)` and exhibits the localization as a morphism of ringed topoi
`(Sh(C/U), O|_U) ⟶ (Sh(C), O)`: the morphism of topoi is `π`, whose inverse image is
restriction along `Over.forget U`, and the structure map is the canonical identification of
`π⁻¹O` with `O|_U`.

This file constructs that morphism of ringed topoi. The localized ringed site is
`AlgebraicGeometry.RingedSite.over`, and the structure map in its inverse-image and direct-image
forms is `AlgebraicGeometry.RingedSite.overInverseImageFsharp` and `.overFsharpAdjoint`; a ringed
site is read as a ringed topos and these are assembled into a `RingedToposHom`.

## Main definitions

* `AlgebraicGeometry.RingedSite.ringedTopos`: a ringed site read as a ringed topos.

## Main results

* `AlgebraicGeometry.RingedSite.ringSheaf_ringedTopos`: the sheaf of rings
  underlying the structure sheaf of `ringedTopos X` is the one underlying that of `X`.

## References

* [Stacks Project, Tag 04IX](https://stacks.math.columbia.edu/tag/04IX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

universe u v w

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, max u v w}) (U : X.C)

/-- A ringed site read as a ringed topos: the same site and the same structure sheaf. -/
abbrev ringedTopos : RingedTopos.{v, u, max u v w} where
  C := X.C
  J := X.J
  O := X.O

/-- The sheaf of rings underlying the structure sheaf of `ringedTopos X` is the sheaf of rings
underlying the structure sheaf of `X`. -/
@[simp]
theorem ringSheaf_ringedTopos :
    DCAG.SheafOfModules.Tensor.ringSheaf (ringedTopos X).O =
      DCAG.SheafOfModules.Tensor.ringSheaf X.O :=
  rfl

end AlgebraicGeometry.RingedSite
