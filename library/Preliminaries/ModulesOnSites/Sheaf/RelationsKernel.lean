/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RelationsKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafSections

/-!
# Relations and the kernel of a morphism from a free sheaf of modules

Let `s` be a finite family of sections of a sheaf of modules `M` over `U`.

## Main results

* `DCAG.SheafOfModules.coordsOver_kernel_mem_relationsSubmodule`: the coordinates of a section of
  the kernel of the morphism from the free sheaf of modules to `M` of `s` are a relation between the
  sections `s`.
* `DCAG.SheafOfModules.exists_kernel_section_coordsOver_eq`: every relation arises in this way.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 01B4](https://stacks.math.columbia.edu/tag/01B4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules

universe u v u'

namespace DCAG.SheafOfModules

/-! ### Kernels are sectionwise, in the injective direction -/

section Kernel

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

universe u₂

/-- The inclusion of a kernel is injective on sections over every object. -/
theorem injective_app_kernel_ι {N P : SheafOfModules.{u₂} R} (g : N ⟶ P) (V : Cᵒᵖ) :
    Function.Injective ((kernel.ι g).val.app V) :=
  (ModuleCat.mono_iff_injective _).mp ((SheafOfModules.evaluation R V).map_mono (kernel.ι g))

end Kernel

/-! ### Coordinates of a section of the free sheaf as a tuple of relations -/

section Coords

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  (M : SheafOfModules.{u} R) {U : C} [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}] {I : Type u} [DecidableEq I] [Fintype I]
  (s : I → ToType (M.val.obj (op U)))

/-- The morphism out of the free sheaf on `s`, evaluated through coordinates in the base. -/
theorem app_freeToOver_eq_sum_smul_coordsOver (V : Over U)
    (e : ToType ((free (R := R.over U) I).val.obj (op V))) :
    (freeToOver M s).val.app (op V) e
      = ∑ i : I, coordsOver V e i • res M V.hom (s i) :=
  (congrArg (fun y => (freeToOver M s).val.app (op V) y)
    (ofCoordsOver_coordsOver V e)).symm.trans
      (freeToOver_app_ofCoordsOver M s V (coordsOver V e))

/-- The coordinates of a section of `free I` over `V` are a relation among `s` if and only if that
section is killed by `freeToOver M s`. -/
theorem coordsOver_mem_relationsSubmodule_iff (V : Over U)
    (e : ToType ((free (R := R.over U) I).val.obj (op V))) :
    coordsOver V e ∈ relationsSubmodule M.val s V
      ↔ (freeToOver M s).val.app (op V) e = 0 := by
  rw [app_freeToOver_eq_sum_smul_coordsOver, LinearMap.mem_ker,
    Fintype.linearCombination_apply]
  exact Iff.rfl

end Coords

/-! ### The two descriptions of the relations agree -/

section CoordsKernel

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  (M : SheafOfModules.{u} R) {U : C} [HasSheafify (J.over U) AddCommGrpCat.{u}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}] {I : Type u} [DecidableEq I] [Fintype I]
  (s : I → ToType (M.val.obj (op U)))

/-- The coordinates of a section of the kernel are a relation among `s`. -/
theorem coordsOver_kernel_mem_relationsSubmodule (V : Over U)
    (w : ToType ((kernel (freeToOver M s)).val.obj (op V))) :
    coordsOver V ((kernel.ι (freeToOver M s)).val.app (op V) w)
      ∈ relationsSubmodule M.val s V :=
  (coordsOver_mem_relationsSubmodule_iff M s V _).mpr
    (congrArg (fun φ : kernel (freeToOver M s) ⟶ M.over U => φ.val.app (op V) w)
      (kernel.condition (freeToOver M s)))

/-- Every relation among `s` over `V` is the coordinate tuple of a section of the kernel. -/
theorem exists_kernel_section_coordsOver_eq (V : Over U)
    (a : I → ToType (R.obj.obj (op V.left))) (ha : a ∈ relationsSubmodule M.val s V) :
    ∃ w : ToType ((kernel (freeToOver M s)).val.obj (op V)),
      coordsOver V ((kernel.ι (freeToOver M s)).val.app (op V) w) = a := by
  obtain ⟨w, hw⟩ := exists_kernel_section (freeToOver M s) (op V) (ofCoordsOver V a)
    ((coordsOver_mem_relationsSubmodule_iff M s V _).mp
      (by rw [coordsOver_ofCoordsOver]; exact ha))
  exact ⟨w, (congrArg (fun y => coordsOver V y) hw).trans (coordsOver_ofCoordsOver V a)⟩

end CoordsKernel

end DCAG.SheafOfModules

end
