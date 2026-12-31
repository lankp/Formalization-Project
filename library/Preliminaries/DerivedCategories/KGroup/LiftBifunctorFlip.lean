/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/KGroup/LiftBifunctorFlip.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import Preliminaries.Categories.Shift.DetectingCommShift
public import Preliminaries.DerivedCategories.KGroup.Ring

/-!
# Naturality of the shift commutation of a restricted bifunctor

## Main results

* `CategoryTheory.Pretriangulated.K0.liftBifunctor_flip_map_commShift`: if the transformations
  `F(-, g)` of a bifunctor commute with the shift, then so do those of its restriction to a
  triangulated subcategory.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Pretriangulated.K0

universe v u

variable {C : Type u} [Category.{v} C]

/-- The components of the isomorphism `liftBifunctorFlipObjCompιIso P F hF Z` are identities. -/
lemma liftBifunctorFlipObjCompιIso_hom_app (P : ObjectProperty C) (F : C ⥤ C ⥤ C)
    (hF : ∀ Y Z : C, P Y → P Z → P ((F.obj Y).obj Z)) (Z Y : P.FullSubcategory) :
    (liftBifunctorFlipObjCompιIso P F hF Z).hom.app Y = 𝟙 _ :=
  rfl

/-- The components of the inverse of `liftBifunctorFlipObjCompιIso P F hF Z` are identities. -/
@[simp]
lemma liftBifunctorFlipObjCompιIso_inv_app (P : ObjectProperty C) (F : C ⥤ C ⥤ C)
    (hF : ∀ Y Z : C, P Y → P Z → P ((F.obj Y).obj Z)) (Z Y : P.FullSubcategory) :
    (liftBifunctorFlipObjCompιIso P F hF Z).inv.app Y = 𝟙 _ :=
  rfl

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable (P : ObjectProperty C) [P.IsTriangulated] (F : C ⥤ C ⥤ C)
  (hF : ∀ Y Z : C, P Y → P Z → P ((F.obj Y).obj Z))

/-- If the transformations `F(-, g)` commute with the shift, then so do those of the restricted
bifunctor. -/
theorem liftBifunctor_flip_map_commShift (csL : ∀ Z : C, (F.flip.obj Z).CommShift ℤ)
    (hL : ∀ {Z Z' : C} (g : Z ⟶ Z'), letI := csL Z; letI := csL Z';
      NatTrans.CommShift (F.flip.map g) ℤ)
    {Z Z' : P.FullSubcategory} (g : Z ⟶ Z') :
    letI := liftBifunctorCommShiftLeft P F hF csL Z
    letI := liftBifunctorCommShiftLeft P F hF csL Z'
    NatTrans.CommShift ((liftBifunctor P F hF).flip.map g) ℤ := by
  let := liftBifunctorCommShiftLeft P F hF csL Z
  let := liftBifunctorCommShiftLeft P F hF csL Z'
  let := csL Z.obj
  let := csL Z'.obj
  have := hL g.hom
  have := Functor.CommShift.ofComp_compatibility (liftBifunctorFlipObjCompιIso P F hF Z) ℤ
  have := Functor.CommShift.ofComp_compatibility (liftBifunctorFlipObjCompιIso P F hF Z') ℤ
  refine NatTrans.CommShift.of_comp_faithful (G := P.ι) ?_
  refine NatTrans.commShift_of_eq_conj (liftBifunctorFlipObjCompιIso P F hF Z)
    (liftBifunctorFlipObjCompιIso P F hF Z') (Functor.whiskerLeft P.ι (F.flip.map g.hom)) ?_
  ext Y
  exact ((Category.comp_id (obj := C) _).symm.trans (Category.id_comp (obj := C) _).symm)

end CategoryTheory.Pretriangulated.K0

end
