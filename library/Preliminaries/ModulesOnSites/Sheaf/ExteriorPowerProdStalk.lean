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
# The exterior power of a direct sum of sheaves of modules, at a stalk

Let `X` be a topological space, `O♯` a sheaf of commutative rings on it and `F`, `G`, `H`
sheaves of `O♯`-modules with `H` split as the direct sum of `F` and `G`. Then for each point `x`
the stalk of the degree-`n` exterior power of `H` decomposes as

`(⋀ⁿ H)_x ≅ ⨁_{p + q = n} (⋀ᵖ F)_x ⊗_{O_x} (⋀^q G)_x`,

which is the stalkwise form of the Künneth decomposition of an exterior power. The splitting of
`H` is used only through the induced splitting of its stalk, so it is taken as a biproduct
datum `F ⇄ H ⇄ G` and the degreewise statement is also available for an arbitrary splitting of
the stalk alone.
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
