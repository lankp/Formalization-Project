/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomSourceCommShift.lean and
DerivedHomSourceTriangulated.lean of the same folder
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Opposite.Functor

/-!
# The shift of the opposite category

Let `C` be a category with a shift by `ℤ`. The shift by `n` on `Cᵒᵖ` is the shift by `-n` on `C`.
This file writes the structure isomorphisms of the shift on `Cᵒᵖ`, and the opposite of a triangle,
as morphisms of `C`.

## Main definitions

* `DCAG.CategoryTheory.OppositeShift.opTriangleMapTriangleIso`: a functor that commutes with the
  shift carries the opposite of a triangle to the opposite of its image.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite Opposite

universe v₁ v₂ u₁ u₂

namespace DCAG.CategoryTheory.OppositeShift

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ]

/-- The object `K[n]` of `Cᵒᵖ` is `K[-n]` in `C`. -/
@[simp]
lemma shiftFunctor_op_obj_unop (K : Cᵒᵖ) (n : ℤ) :
    ((shiftFunctor Cᵒᵖ n).obj K).unop = (shiftFunctor C (-n)).obj K.unop := rfl

/-- The morphism `f[n]` of `Cᵒᵖ` is `f[-n]` in `C`. -/
@[simp]
lemma shiftFunctor_op_map_unop {K L : Cᵒᵖ} (f : K ⟶ L) (n : ℤ) :
    ((shiftFunctor Cᵒᵖ n).map f).unop = (shiftFunctor C (-n)).map f.unop := rfl

/-- `CategoryTheory.Pretriangulated.shiftFunctorOpIso` is the identity in `C`. -/
@[simp]
lemma shiftFunctorOpIso_hom_app_unop (K : Cᵒᵖ) (n : ℤ) :
    ((shiftFunctorOpIso C n (-n) (add_neg_cancel n)).hom.app K).unop = 𝟙 _ := rfl

/-- The inverse of `CategoryTheory.Pretriangulated.shiftFunctorOpIso` is the identity in `C`. -/
@[simp]
lemma shiftFunctorOpIso_inv_app_unop (K : Cᵒᵖ) (n : ℤ) :
    ((shiftFunctorOpIso C n (-n) (add_neg_cancel n)).inv.app K).unop = 𝟙 _ := rfl

/-- The isomorphism `K ≅ K[0]` of `Cᵒᵖ` is `K[0] ≅ K` in `C`. -/
lemma shiftFunctorZero_op_inv_app_unop (K : Cᵒᵖ) :
    ((shiftFunctorZero Cᵒᵖ ℤ).inv.app K).unop = (shiftFunctorZero C ℤ).hom.app K.unop := by
  have : ((shiftFunctorOpIso C 0 0 (zero_add 0)).inv.app K).unop = 𝟙 _ := rfl
  simp [Pretriangulated.shiftFunctorZero_op_inv_app, this]

/-- The isomorphism `K[a][b] ≅ K[a + b]` of `Cᵒᵖ` is `K[-(a + b)] ≅ K[-a][-b]` in `C`. -/
lemma shiftFunctorAdd_op_inv_app_unop (K : Cᵒᵖ) (a b : ℤ) :
    ((shiftFunctorAdd Cᵒᵖ a b).inv.app K).unop =
      (shiftFunctorAdd' C (-a) (-b) (-(a + b)) (by lia)).hom.app K.unop := by
  rw [← shiftFunctorAdd'_eq_shiftFunctorAdd,
    Pretriangulated.shiftFunctorAdd'_op_inv_app K a b (a + b) rfl (-a) (-b) (-(a + b))
      (by lia) (by lia) (by lia)]
  dsimp only [unop_comp, Quiver.Hom.unop_op]
  simp

/-- The counit of `CategoryTheory.Pretriangulated.opShiftFunctorEquivalence` is `Y[n][-n] ≅ Y`. -/
lemma opShiftFunctorEquivalence_counitIso_inv_app_unop (Y : C) (n : ℤ) :
    ((opShiftFunctorEquivalence C n).counitIso.inv.app (op Y)).unop =
      (shiftFunctorCompIsoId C n (-n) (by lia)).hom.app Y :=
  (congrArg Quiver.Hom.unop
    (Pretriangulated.opShiftFunctorEquivalence_counitIso_inv_app (op Y) n (-n) (by lia))).trans
      (Category.id_comp _)

/-- The third morphism of the opposite of a triangle `T` is the shift of `T.mor₃` by `-1`. -/
lemma opTriangle_mor₃_unop (T : Triangle C) :
    ((triangleOpEquivalence C).functor.obj (op T)).mor₃.unop =
      T.mor₃⟦(-1 : ℤ)⟧' ≫ (shiftFunctorCompIsoId C 1 (-1) (by lia)).hom.app T.obj₁ :=
  congrArg (T.mor₃⟦(-1 : ℤ)⟧' ≫ ·) (opShiftFunctorEquivalence_counitIso_inv_app_unop T.obj₁ 1)

variable {D : Type u₂} [Category.{v₂} D] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ]

/-- The isomorphism `Fᵒᵖ(X[n]) ≅ Fᵒᵖ(X)[n]` is `F(X)[-n] ≅ F(X[-n])` in `D`. -/
lemma op_commShiftIso_hom_app_unop (X : Cᵒᵖ) (n : ℤ) :
    ((F.op.commShiftIso n).hom.app X).unop = (F.commShiftIso (-n)).inv.app X.unop := by
  refine (congrArg Quiver.Hom.unop
    (Functor.op_commShiftIso_hom_app F X n (-n) (by lia))).trans ?_
  refine (Category.assoc _ _ _).trans <| (Category.id_comp _).trans ?_
  exact (congrArg (_ ≫ ·) (F.map_id _)).trans (Category.comp_id _)

/-- The third morphisms of the two triangles of `opTriangleMapTriangleIso` agree. -/
private lemma map_opTriangle_mor₃ (T : Triangle C) :
    (F.map T.mor₃ ≫ (F.commShiftIso 1).hom.app T.obj₁)⟦(-1 : ℤ)⟧' ≫
        (shiftFunctorCompIsoId D 1 (-1) (by lia)).hom.app (F.obj T.obj₁) =
      (F.commShiftIso (-1)).inv.app T.obj₃ ≫ F.map (T.mor₃⟦(-1 : ℤ)⟧' ≫
        (shiftFunctorCompIsoId C 1 (-1) (by lia)).hom.app T.obj₁) := by
  rw [Functor.map_comp F, Functor.map_shiftFunctorCompIsoId_hom_app,
    Functor.commShiftIso_hom_naturality_assoc, Iso.inv_hom_id_app_assoc, Functor.map_comp,
    Category.assoc]

/-- A functor that commutes with the shift carries the opposite of a triangle to the opposite of
its image. -/
noncomputable def opTriangleMapTriangleIso (T : Triangle C) :
    (triangleOpEquivalence D).functor.obj (op (F.mapTriangle.obj T)) ≅
      F.op.mapTriangle.obj ((triangleOpEquivalence C).functor.obj (op T)) :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) <| by
      refine (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans <|
        (Category.comp_id _).trans <| Eq.trans ?_ (Category.id_comp _).symm
      apply Quiver.Hom.unop_inj
      refine (opTriangle_mor₃_unop (F.mapTriangle.obj T)).trans <|
        (map_opTriangle_mor₃ F T).trans (Eq.symm ?_)
      exact congrArg₂ (· ≫ ·) (op_commShiftIso_hom_app_unop F _ 1)
        (congrArg F.map (opTriangle_mor₃_unop T))

end DCAG.CategoryTheory.OppositeShift

end
