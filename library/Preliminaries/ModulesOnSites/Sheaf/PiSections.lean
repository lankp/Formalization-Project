/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PiSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

/-!
# The sections of a product of sheaves of modules
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u u'

namespace SheafOfModules

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- The sections of `∏ F i` over `U` are the families of sections of the `F i` over `U`. -/
theorem bijective_pi_π_val_app {ι : Type} (F : ι → SheafOfModules.{w} R)
    [HasProduct F] (U : Cᵒᵖ) :
    Function.Bijective (fun x : (∏ᶜ F).val.obj U ↦ fun i ↦ ((Pi.π F i).val.app U).hom x) := by
  let E := SheafOfModules.forget.{w} R ⋙ PresheafOfModules.evaluation.{w} R.obj U
  let e := PreservesProduct.iso E F ≪≫ ModuleCat.piIsoPi (fun i ↦ E.obj (F i))
  have he : (fun x : (∏ᶜ F).val.obj U ↦ fun i ↦ ((Pi.π F i).val.app U).hom x) = e.hom := by
    funext x i
    have h1 : ((Pi.π F i).val.app U).hom x =
        (Pi.π (fun i ↦ E.obj (F i)) i).hom ((piComparison E F).hom x) :=
      (congrArg (fun k ↦ ModuleCat.Hom.hom k x) (piComparison_comp_π E F i)).symm
    have h2 := congrArg (fun k ↦ k.hom ((piComparison E F).hom x))
      (ModuleCat.piIsoPi_hom_ker_subtype (fun i ↦ E.obj (F i)) i)
    rw [h1]
    exact (h2).symm
  rw [he]
  exact ConcreteCategory.bijective_of_isIso e.hom

end SheafOfModules
