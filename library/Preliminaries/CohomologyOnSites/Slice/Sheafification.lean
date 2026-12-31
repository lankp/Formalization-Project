/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization

/-!
# Sheafification on the slices of a ringed site

Let `X = (C, J, O)` be a ringed site and `U ∈ C`. The topology of the ringed site `X/U` is the
topology `J/U` of `C/U`, so the conditions on sheafification for `J/U` hold for `X/U`.

## Main results

* `AlgebraicGeometry.RingedSite.sliceHasSheafify`: sheafification exists on `X/U`.
* `AlgebraicGeometry.RingedSite.sliceWEqualsLocallyBijective`: on `X/U` the weak equivalences of
  presheaves are the locally bijective morphisms.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.RingedSite

universe w' u v w

variable (X : RingedSite.{u, v, w}) (U : X.C)

/-- If presheaves of abelian groups on `(C/U, J/U)` have a sheafification, so do those on the ringed
site `X/U`. -/
instance sliceHasSheafify [HasSheafify (X.J.over U) AddCommGrpCat.{w'}] :
    HasSheafify (X.over U).J AddCommGrpCat.{w'} :=
  ‹HasSheafify (X.J.over U) AddCommGrpCat.{w'}›

/-- If the weak equivalences of presheaves of abelian groups on `(C/U, J/U)` are the locally
bijective morphisms, this holds on the ringed site `X/U`. -/
instance sliceWEqualsLocallyBijective
    [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w'}] :
    (X.over U).J.WEqualsLocallyBijective AddCommGrpCat.{w'} :=
  ‹(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w'}›

end AlgebraicGeometry.RingedSite

end
