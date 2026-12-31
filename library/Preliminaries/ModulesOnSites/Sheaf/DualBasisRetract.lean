/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DualBasisRetract.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorDualEndomorphism

/-!
# The dual basis of a direct summand of a free sheaf of modules

Let `F` be a sheaf of modules whose restriction to `U` is a direct summand of a finite free sheaf of
modules.

## Main definitions

* `DCAG.SheafOfModules.FiniteDualBasis.ofRetract`: the finite dual basis of `F` over `U`.

## References

* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [Stacks Project, Tag 0FNZ](https://stacks.math.columbia.edu/tag/0FNZ) — the converse direction, an
  exact pairing makes `F` locally a finite free summand.
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM) — the internal hom, whose
  sections over `U` are the morphisms of presheaves of modules on the slice site `C/U`.
-/

@[expose] public section

open CategoryTheory Opposite SheafOfModules

universe v u

namespace DCAG.SheafOfModules.FiniteDualBasis

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  {F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)}
  {U : C} [HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  {I : Type (max u v)}

/-- The section of `F` over `U` that is the image of the `j`-th basis section of the free sheaf of
modules. -/
noncomputable def retractSections
    (h : Retract (F.over U) (free (R := (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪).over U) I)) (j : I) :
    F.val.obj (op U) :=
  (freeHomEquiv (F.over U) h.r j).eval (op (Over.mk (𝟙 U)))

/-- The section of the dual of `F` over `U` that is the `j`-th coordinate of the inclusion into the
free sheaf of modules. -/
@[sga "3 VIB 11.8" "more general"]
noncomputable def retractCoords [DecidableEq I]
    (h : Retract (F.over U) (free (R := (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪).over U) I)) (j : I) :
    (dualSheaf 𝒪 h𝒪 F).val.obj (op U) :=
  (h.i ≫ freeProj j).val

/-- The retraction is the morphism determined by the basis sections. -/
theorem retract_r_eq_freeToOver
    (h : Retract (F.over U) (free (R := (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪).over U) I)) :
    h.r = freeToOver F (retractSections 𝒪 h𝒪 h) :=
  ((freeHomEquiv (F.over U)).symm_apply_apply h.r).symm.trans
    (freeHomEquiv_symm_eq_freeToOver F _)

/-- The dual-basis identity for the families attached to a retract. -/
theorem span_of_retract [Fintype I] [DecidableEq I]
    (h : Retract (F.over U) (free (R := (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪).over U) I))
    (V : (Over U)ᵒᵖ) (g : F.val.obj (op V.unop.left)) :
    ∑ j, dualApp (retractCoords 𝒪 h𝒪 h j) V g •
      resSection V (retractSections 𝒪 h𝒪 h j) = g := by
  have hid : (freeToOver F (retractSections 𝒪 h𝒪 h)).val.app V (h.i.val.app V g) = g := by
    rw [← retract_r_eq_freeToOver 𝒪 h𝒪 h]
    exact congrArg (fun φ : F.over U ⟶ F.over U => φ.val.app V g) h.retract
  have hcoords := freeToOver_app_ofCoordsOver F (retractSections 𝒪 h𝒪 h) V.unop
    (coordsOver (R := DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪) V.unop
      (h.i.val.app V g))
  rw [ofCoordsOver_coordsOver] at hcoords
  exact hcoords.symm.trans hid

/-- A retract of `F|_U` onto a finite free sheaf of modules is a finite dual basis. Its basis
sections are `retractSections` and its dual coordinates are `retractCoords`. -/
noncomputable def ofRetract [Fintype I] [DecidableEq I]
    (h : Retract (F.over U) (free (R := (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪).over U) I)) :
    FiniteDualBasis 𝒪 h𝒪 F U I where
  e := retractSections 𝒪 h𝒪 h
  lam := retractCoords 𝒪 h𝒪 h
  span := span_of_retract 𝒪 h𝒪 h

/-- The basis sections of `ofRetract h` are `retractSections h`. -/
@[simp]
lemma ofRetract_e [Fintype I] [DecidableEq I]
    (h : Retract (F.over U) (free (R := (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪).over U) I)) :
    (ofRetract 𝒪 h𝒪 h).e = retractSections 𝒪 h𝒪 h := rfl

/-- The dual coordinates of `ofRetract h` are `retractCoords h`. -/
@[simp]
lemma ofRetract_lam [Fintype I] [DecidableEq I]
    (h : Retract (F.over U) (free (R := (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪).over U) I)) :
    (ofRetract 𝒪 h𝒪 h).lam = retractCoords 𝒪 h𝒪 h := rfl

end DCAG.SheafOfModules.FiniteDualBasis

end
