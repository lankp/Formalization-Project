/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricStalkSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerStalk

/-!
# Sheafification of a presheaf of modules on stalks

## Main results

* `SheafOfModules.isIso_stalkFunctor_map_sheafifyUnit`: the morphism of a presheaf of modules into
  its sheafification is an isomorphism on stalks.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace CategoryTheory.Sheaf

universe u

namespace SheafOfModules

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}

/-! ### The sheafification unit is a stalk isomorphism -/

/-- The morphism of a presheaf of modules into its sheafification is an isomorphism on stalks. -/
theorem isIso_stalkFunctor_map_sheafifyUnit
    (M : PresheafOfModules.{u} (Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
    (x : ↥X) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf _).map
        (PresheafOfModules.sheafifyUnit
          (toRingCatMap (Opens.grothendieckTopology ↥X) (𝟙 Osharp.obj)) M))) :=
  PresheafOfModules.isIso_stalkFunctor_map_toSheafify x M.presheaf

end SheafOfModules

end
