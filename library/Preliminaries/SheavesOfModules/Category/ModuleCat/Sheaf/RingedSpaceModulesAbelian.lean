/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedSpaceModulesAbelian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafComparison
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaPerfect

/-!
# Sheaves of modules on a ringed space form an abelian category

For a ringed space `Z` whose underlying space and structure sheaf live in one universe `u`, the
category of sheaves of `𝒪_Z`-modules is abelian.

## Main results

* `DCAG.AssociatedSheaf.abelianModulesRingSheaf`: `Mod(𝒪_Z)` is abelian, at the spelling
  `SheafOfModules (structureSheafRing Z)`.

## Implementation notes

The sheafification of abelian presheaves on the opens of `Z` with values in `AddCommGrpCat.{u}`
and the identification of its weak equivalences with the locally bijective maps are
`DCAG.Cohomology.ProjectionFormulaPerfect.hasSheafifyOpens` and
`DCAG.Cohomology.ProjectionFormulaPerfect.wEqualsLocallyBijectiveOpens`. The instance is not
global; a consumer activates it with `attribute [local instance]`.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.AssociatedSheaf

attribute [local instance] DCAG.Cohomology.ProjectionFormulaPerfect.hasSheafifyOpens
  DCAG.Cohomology.ProjectionFormulaPerfect.wEqualsLocallyBijectiveOpens

/-- Sheaves of modules on a ringed space form an abelian category, at the spelling
`SheafOfModules (structureSheafRing Z)`. -/
@[instance_reducible] def abelianModulesRingSheaf (Z : RingedSpace.{u, u}) :
    Abelian (SheafOfModules.{u} (structureSheafRing Z)) :=
  _root_.SheafOfModules.instAbelian _

end DCAG.AssociatedSheaf

end
