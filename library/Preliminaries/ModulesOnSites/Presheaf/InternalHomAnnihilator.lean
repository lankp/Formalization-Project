/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/InternalHomAnnihilator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.InternalHom

/-!
# Sections that annihilate the internal Hom

Let `F` and `G` be presheaves of modules over a presheaf of commutative rings `O`, and let `f` be a
section of `O` over an object `U`.

## Main results

* `smulHom_eq_zero`: if `f` annihilates `G|_U`, then `f` annihilates every morphism `F|_U ⟶ G|_U`.
* `smulHom_eq_zero_of_source`: if `f` annihilates `F|_U`, then `f` annihilates every morphism `F|_U
  ⟶ G|_U`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG (ringPresheaf)

universe v u t

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{t})
  (F G : PresheafOfModules.{t} (ringPresheaf O))

/-- If `f` annihilates `G|_U`, then multiplication by `f` on `G|_U` is zero. -/
theorem multEndoHom_eq_zero (U : C) (f : (ringPresheaf O).obj (op U))
    (h : ∀ (V : (Over U)ᵒᵖ) (x : ((restrFun O U).obj G).obj V), fRestr O U f V • x = 0) :
    multEndoHom O G U f = 0 := by
  refine PresheafOfModules.hom_ext fun V => ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact h V x

/-- If `f` annihilates `G|_U`, then `f` annihilates every morphism `F|_U ⟶ G|_U`. -/
theorem smulHom_eq_zero (U : C) (f : (ringPresheaf O).obj (op U))
    (h : ∀ (V : (Over U)ᵒᵖ) (x : ((restrFun O U).obj G).obj V), fRestr O U f V • x = 0)
    (α : (restrFun O U).obj F ⟶ (restrFun O U).obj G) :
    smulHom O F G U f α = 0 := by
  rw [smulHom, multEndoHom_eq_zero O G U f h, comp_zero]

/-- If `f` annihilates `F|_U`, then `f` annihilates every morphism `F|_U ⟶ G|_U`. -/
theorem smulHom_eq_zero_of_source (U : C) (f : (ringPresheaf O).obj (op U))
    (h : ∀ (V : (Over U)ᵒᵖ) (x : ((restrFun O U).obj F).obj V), fRestr O U f V • x = 0)
    (α : (restrFun O U).obj F ⟶ (restrFun O U).obj G) :
    smulHom O F G U f α = 0 := by
  refine PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change fRestr O U f V • (α.app V).hom x = 0
  rw [← map_smul, h V x, map_zero]

end
