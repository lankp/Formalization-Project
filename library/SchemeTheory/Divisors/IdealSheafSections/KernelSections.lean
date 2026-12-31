/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/IdealSheafSections/KernelSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

/-!
# Sections of the kernel of a map of sheaves of modules

## Main results

* `DCAG.SheafOfModules.injective_kernel_ι_app`: the inclusion of the kernel is injective on
  sections.
* `DCAG.SheafOfModules.app_kernel_ι_app`: the map vanishes on the sections of its kernel.

## References

* [Stacks Project, Tag 01C2](https://stacks.math.columbia.edu/tag/01C2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  {M N : SheafOfModules.{w} R} (α : M ⟶ N) (V : Cᵒᵖ)

/-- Evaluation of a sheaf of modules at an object of the site is an additive functor. -/
instance evaluation_additive : (_root_.SheafOfModules.evaluation.{w} R V).Additive :=
  inferInstanceAs (Functor.Additive
    (_root_.SheafOfModules.forget R ⋙ PresheafOfModules.evaluation R.obj V))

/-- The inclusion of the kernel is injective on sections. -/
lemma injective_kernel_ι_app : Function.Injective ((kernel.ι α).val.app V) :=
  (ModuleCat.mono_iff_injective _).1
    (Functor.map_mono (_root_.SheafOfModules.evaluation.{w} R V) (kernel.ι α))

/-- A section of the kernel is annihilated by `α`. -/
lemma app_kernel_ι_app (y : (kernel α).val.obj V) :
    (α.val.app V) ((kernel.ι α).val.app V y) = 0 := by
  have h := congrArg (fun (f : kernel α ⟶ N) ↦
    (_root_.SheafOfModules.evaluation.{w} R V).map f) (kernel.condition α)
  simp only [Functor.map_comp, Functor.map_zero] at h
  exact ConcreteCategory.congr_hom h y

end DCAG.SheafOfModules

end
