/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeQuasicoherentSubobjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.EssentiallySmall
import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteModules
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sheaves of modules on an essentially small site

Let `(C, J)` be a site such that `C` is equivalent to a category that is small in the universe `u`,
and let `R` be a sheaf of rings on it with values in `u`. The sheaves of `R`-modules with sections
in `u` form a Grothendieck abelian category.

## Main results

* `SheafOfModules.isGrothendieckAbelian_of_essentiallySmall`: this statement.
-/

public section

open CategoryTheory Limits

universe u v w

namespace SheafOfModules

/-- The sheaves of modules over a sheaf of rings on an essentially small site form a Grothendieck
abelian category. -/
@[sga "4 II 6.7" "special case"]
theorem isGrothendieckAbelian_of_essentiallySmall {C : Type v} [Category.{w} C]
    [EssentiallySmall.{u} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) := by
  let e := equivSmallModel.{u} C
  have (W : Cᵒᵖ) : HasLimitsOfShape (StructuredArrow W e.inverse.op) AddCommGrpCat.{u} :=
    hasLimitsOfShape_of_essentiallySmall _ _
  exact IsGrothendieckAbelian.of_equivalence (DCAG.DenseSubsiteModules.moduleRestrictionEquivalence
    (e.inverse.inducedTopology J) J e.inverse R).symm

end SheafOfModules

end
