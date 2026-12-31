/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorPowerProdStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorStalkUngraded
public import Preliminaries.CommutativeAlgebra.ExteriorAlgebra.Prod
public import Mathlib.LinearAlgebra.DFinsupp

/-!
# Functoriality of the maps on stalks of sheaves of modules

Let `X` be a topological space and `O♯` a sheaf of commutative rings on it. If `f ≫ g = h` for
morphisms of sheaves of `O♯`-modules, then the maps on the stalks at a point `x` satisfy
`g_x ∘ f_x = h_x`.

## Main results

* `stalkMapL_comp_of_comp_eq_comp`: this statement for the `O♯_x`-linear maps
  `PresheafOfModules.stalkMapL`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits TopologicalSpace Opposite
open scoped DirectSum TensorProduct

universe u

namespace SheafOfModules

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {F G H : SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}

/-! ### The stalk of a split sheaf of modules -/

/-- The stalk map is functorial: a relation between composites of morphisms of sheaves of modules
gives the corresponding relation between composites of stalk maps. -/
theorem stalkMapL_comp_of_comp_eq_comp (x : ↥X) {M N P : SheafOfModules.{u}
      (toRingCat (Opens.grothendieckTopology ↥X) Osharp)} (f : M ⟶ N) (g : N ⟶ P) (h : M ⟶ P)
    (hfg : f ≫ g = h) :
    (PresheafOfModules.stalkMapL x g.val).comp (PresheafOfModules.stalkMapL x f.val)
      = PresheafOfModules.stalkMapL x h.val := by
  subst hfg
  refine LinearMap.ext fun m => ?_
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf m
  rw [LinearMap.comp_apply]
  exact (congrArg (fun z => PresheafOfModules.stalkMapL x g.val z)
      (PresheafOfModules.stalkMapL_germ x f.val U hU s)).trans
    ((PresheafOfModules.stalkMapL_germ x g.val U hU _).trans
      (PresheafOfModules.stalkMapL_germ x (f ≫ g).val U hU s).symm)

end SheafOfModules
