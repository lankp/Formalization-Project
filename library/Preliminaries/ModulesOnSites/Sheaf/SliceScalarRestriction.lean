/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SliceScalarRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover

/-!
# The structure sheaf of a slice

Let `U` be an object of a site with a sheaf of rings `R`. The presheaves of rings `(R.over U).obj`
and `(Over.forget U).op ⋙ R.obj` have the same sections.

## Main definitions

* `DCAG.SheafOfModules.overScalarsHom`: the identity morphism between them.

## Main results

* `DCAG.SheafOfModules.coordsOver_smul`: the coordinates of a multiple of a section of a free sheaf
  of modules on the slice.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 01B4](https://stacks.math.columbia.edu/tag/01B4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules

universe u w v u'

namespace DCAG.SheafOfModules

/-! ### The identity restriction of scalars across the slice/base boundary -/

section Bridge

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- The identity morphism from `(Over.forget U).op ⋙ R.obj` to `(R.over U).obj`. -/
noncomputable def overScalarsHom (R : Sheaf J RingCat.{u}) (U : C) :
    (Over.forget U).op ⋙ R.obj ⟶ (R.over U).obj := 𝟙 _

/-- The component of `overScalarsHom R U` at `V` is the identity on `R(V.left)`. -/
@[simp]
lemma overScalarsHom_app_apply {U : C} (V : (Over U)ᵒᵖ)
    (a : ToType (R.obj.obj (op V.unop.left))) : (overScalarsHom R U).app V a = a := rfl

end Bridge

/-! ### Coordinates on a finite free sheaf of modules, over the base scalars -/

section Coords

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {U : C} [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}] {ι : Type u} [DecidableEq ι]

/-- Taking coordinates in the base is linear, for the base scalars acting through
`DCAG.SheafOfModules.overScalarsHom`. -/
lemma coordsOver_smul (V : Over U) (a : ToType (R.obj.obj (op V.left)))
    (e : ToType ((free (R := R.over U) ι).val.obj (op V))) (i : ι) :
    coordsOver V ((overScalarsHom R U).app (op V) a • e) i = a * coordsOver V e i :=
  ((freeProj (S := R.over U) i).val.app (op V)).hom.map_smul _ _

/-- Taking coordinates in the base commutes with linear combinations, the scalars in `R(W.left)`
acting through `DCAG.SheafOfModules.overScalarsHom`. -/
lemma coordsOver_sum_smul (W : Over U) {κ : Type*} (d : Finset κ)
    (c : κ → ToType (R.obj.obj (op W.left)))
    (e : κ → ToType ((free (R := R.over U) ι).val.obj (op W))) (i : ι) :
    coordsOver W (∑ k ∈ d, (overScalarsHom R U).app (op W) (c k) • e k) i
      = ∑ k ∈ d, c k * coordsOver W (e k) i :=
  (map_sum ((freeProj (S := R.over U) i).val.app (op W)).hom _ d).trans
    (Finset.sum_congr rfl fun k _ => coordsOver_smul W (c k) (e k) i)

variable {K : SheafOfModules.{u} (R.over U)} (g : K ⟶ free (R := R.over U) ι)

/-- The coordinates of the image of a section under a morphism to a free sheaf are compatible with
restriction. -/
lemma coordsOver_app_map {W' W : Over U} (h : W' ⟶ W) (x : ToType (K.val.obj (op W))) (i : ι) :
    coordsOver W' (g.val.app (op W') (K.val.map h.op x)) i =
      R.obj.map h.left.op (coordsOver W (g.val.app (op W) x) i) :=
  (congrArg (fun z => coordsOver W' z i) (PresheafOfModules.naturality_apply g.val h.op x)).trans
    (coordsOver_map h _ i)

/-- The coordinates of the image of a linear combination under a morphism to a free sheaf. -/
lemma coordsOver_app_sum_smul (W : Over U) {κ : Type*} (d : Finset κ)
    (c : κ → ToType (R.obj.obj (op W.left))) (e : κ → ToType (K.val.obj (op W))) (i : ι) :
    coordsOver W (g.val.app (op W) (∑ k ∈ d, (overScalarsHom R U).app (op W) (c k) • e k)) i
      = ∑ k ∈ d, c k * coordsOver W (g.val.app (op W) (e k)) i := by
  rw [map_sum, ← coordsOver_sum_smul]
  exact congrArg (fun z => coordsOver W z i) (Finset.sum_congr rfl fun k _ =>
    (g.val.app (op W)).hom.map_smul _ _)

end Coords

end DCAG.SheafOfModules

end
