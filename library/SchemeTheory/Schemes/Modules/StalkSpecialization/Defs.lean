/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Topology.Sheaves.CommRingCat
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit

/-!
# The specialization maps of the stalks of a module

For a specialization `y ⤳ x` of points of a scheme and an `𝒪`-module `F`, the map `F_x ⟶ F_y`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.specializationMap`.
-/

@[expose] public section

open DCAG.ModuleSkyscraper

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {W : Scheme.{u}}

/-- The specialization map `F_x ⟶ F_y` of the stalks of a module, for `y ⤳ x`. -/
noncomputable def specializationMap (F : W.Modules) {y x : W} (h : y ⤳ x) :
    (modulesStalkFunctor W x).obj F →+ (modulesStalkFunctor W y).obj F :=
  (F.presheaf.stalkSpecializes h).hom

end AlgebraicGeometry.Scheme.Modules
