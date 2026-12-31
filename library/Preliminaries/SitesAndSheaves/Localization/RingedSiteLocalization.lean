/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Localization/RingedSiteLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# Localization of a ringed site at an object

## Main definitions

* `AlgebraicGeometry.RingedSite.over`: the localization of a ringed site `(C, O)` at an object
  `U`: the slice `C/U` with the restriction of `O`.

## Main results

* `AlgebraicGeometry.RingedSite.over_O_obj_obj`: the value of its structure sheaf at `V ⟶ U` is
  `O(V)`.

## References

* [Stacks Project, Tag 04IX](https://stacks.math.columbia.edu/tag/04IX)
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry.RingedSite

/-- The localization of a ringed site at an object `U`: the slice over `U` with the restriction of
the structure sheaf. -/
@[implicit_reducible, stacks 04IX "localized ringed site"]
def over (X : RingedSite.{u, v, w}) (U : X.C) : RingedSite.{max u v, v, w} where
  C := Over U
  J := X.J.over U
  O := X.O.over U

/-- The structure sheaf of the localization is the restriction of the structure sheaf. -/
@[simp]
theorem over_O (X : RingedSite.{u, v, w}) (U : X.C) : (X.over U).O = X.O.over U := rfl

/-- The value of the structure sheaf of the localization at `V ⟶ U` is `O(V)`. -/
@[simp]
theorem over_O_obj_obj (X : RingedSite.{u, v, w}) (U : X.C) (V : (Over U)ᵒᵖ) :
    (X.over U).O.obj.obj V = X.O.obj.obj (Opposite.op V.unop.left) := rfl

end AlgebraicGeometry.RingedSite
