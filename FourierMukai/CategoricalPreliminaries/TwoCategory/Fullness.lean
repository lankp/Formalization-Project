/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CategoricalPreliminaries.TwoCategory.Triangulated
public import FourierMukai.ForMathlib.Algebra.Homology.HomotopyCategory.ShiftInvariant
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.Logic.Equiv.Bool

/-!
# The containments of `Triang` in `Trans` and of `Trans` in `Cat` are not full

Triangulated categories are contained in categories with translation, and these in categories
[GL26, Appendix B].  Neither containment is full on 1-morphisms, even up to isomorphism: this file
gives, for each, two objects of the smaller 2-category and a 1-morphism between them in the larger
one that is isomorphic to no 1-morphism of the smaller.  Both are constant functors.

* The constant functor at `P` on a nonempty category underlies a 1-morphism of categories with
  translation only if `P` is isomorphic to its translate.  In a category with two objects and only
  identity morphisms, whose translation exchanges the objects, no object is.
* The constant functor at an object `P` with `P ≅ P⟦1⟧` is a 1-morphism of categories with
  translation; it is isomorphic to a triangulated functor only if `P` is zero.  In the homotopy
  category of complexes, the complex with one nonzero object in every degree and zero differentials
  is isomorphic to its shift and is not zero.

## Main results

* `Trans.CatWithTranslation.exists_forall_isEmpty_forget_map_iso`:
  `Trans → Cat` is not full on 1-morphisms.
* `Triang.exists_forall_isEmpty_toCatWithTranslation_map_iso`:
  `Triang → Trans` is not full on 1-morphisms.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  Appendix B.
-/

public section

universe v u

namespace FourierMukai.CategoricalPreliminaries

open CategoryTheory Functor Limits

namespace Trans.CatWithTranslation

/-- If the object `P` of `Y` is not isomorphic to its translate, then for every category with
translation `X` with an object some functor from `X` to `Y` is isomorphic to the functor of no
1-morphism of categories with translation.  The constant functor at `P` is an example. -/
theorem exists_forall_isEmpty_forget_map_iso_of_isEmpty_iso (X : CatWithTranslation.{v, u})
    [Nonempty X.toTransCat.base] {Y : CatWithTranslation.{v, u}} {P : Y.toTransCat.base}
    (hP : IsEmpty (P ≅ Y.toTransCat.T.obj P)) :
    ∃ F : forget.obj X ⟶ forget.obj Y, ∀ f : X ⟶ Y, IsEmpty (forget.map f ≅ F) := by
  refine ⟨Cat.Hom.ofFunctor ((const _).obj P), fun f ↦ ⟨fun e ↦ ?_⟩⟩
  let A := Classical.arbitrary X.toTransCat.base
  let i : f.hom.F ≅ (const _).obj P := Cat.Hom.toNatIso e
  exact hP.false ((i.app (X.toTransCat.T.obj A)).symm ≪≫ f.hom.ξ.app A ≪≫
    Y.toTransCat.T.mapIso (i.app A))

/-- Some category with translation has an object, and none of its objects is isomorphic to its
translate.  The category with two objects and only identity morphisms, with the translation that
exchanges the objects, is an example. -/
theorem exists_nonempty_and_forall_isEmpty_iso_translation_obj :
    ∃ Y : CatWithTranslation.{v, u}, Nonempty Y.toTransCat.base ∧
      ∀ P, IsEmpty (P ≅ Y.toTransCat.T.obj P) := by
  let E := ULiftHomULiftCategory.equiv.{v, u} (Discrete Bool)
  refine ⟨of _ (E.inverse ⋙ (Discrete.equivalence Equiv.boolNot).functor ⋙ E.functor),
    ⟨E.functor.obj ⟨true⟩⟩, fun P ↦ ⟨fun e ↦ ?_⟩⟩
  have h := Discrete.eq_of_hom (E.inverse.map e.hom ≫ E.unitIso.inv.app _)
  exact Bool.not_ne_self _ h.symm

/-- **[GL26, Appendix B]**, introduction: the containment of `Trans` in `Cat` is not full on
1-morphisms.  There are categories with translation and a functor between their underlying
categories that is isomorphic to the functor of no 1-morphism of categories with translation.

Source statement: $\mathbf{Triang}\subseteq\mathbf{Trans}\subseteq\mathbf{Cat}$, where the first
containment is full on $2$-morphisms, and none of the containments is full on $1$-morphisms.

This is the second containment; the functor is not even isomorphic to one in the image.  The first
is `Triang.exists_forall_isEmpty_toCatWithTranslation_map_iso`. -/
theorem exists_forall_isEmpty_forget_map_iso :
    ∃ (X Y : CatWithTranslation.{v, u}) (F : forget.obj X ⟶ forget.obj Y),
      ∀ f : X ⟶ Y, IsEmpty (forget.map f ≅ F) := by
  obtain ⟨Y, ⟨P⟩, hY⟩ := exists_nonempty_and_forall_isEmpty_iso_translation_obj.{v, u}
  have : Nonempty Y.toTransCat.base := ⟨P⟩
  exact ⟨Y, Y, exists_forall_isEmpty_forget_map_iso_of_isEmpty_iso Y (hY P)⟩

end Trans.CatWithTranslation

namespace Triang

open ZeroObject

/-- If `P` is a nonzero object of `Y` with `P ≅ P⟦1⟧`, then for every triangulated category `X` some
1-morphism of categories with translation from `X` to `Y` is isomorphic to no triangulated functor.
The constant functor at `P` is an example. -/
theorem exists_forall_isEmpty_toCatWithTranslation_map_iso_of_iso_shift (X : TriangCat.{v, u})
    {Y : TriangCat.{v, u}} {P : Y.base} (e : P ≅ P⟦(1 : ℤ)⟧) (hP : ¬ IsZero P) :
    ∃ g : toCatWithTranslation.obj X ⟶ toCatWithTranslation.obj Y,
      ∀ f : X ⟶ Y, IsEmpty (toCatWithTranslation.map f ≅ g) := by
  refine ⟨Trans.CatWithTranslation.homOf ((const _).obj P) (NatIso.ofComponents fun _ ↦ e),
    fun f ↦ ⟨fun i ↦ hP ?_⟩⟩
  let j : f.F ≅ (const _).obj P :=
    Cat.Hom.toNatIso (Trans.CatWithTranslation.forget.map₂Iso i)
  exact (f.F.map_isZero (isZero_zero X.base)).of_iso (j.app 0).symm

/-- Some triangulated category has a nonzero object `P` with `P ≅ P⟦1⟧`.  The homotopy category
of complexes of abelian groups is an example. -/
theorem exists_iso_shift_and_not_isZero :
    ∃ (Y : TriangCat.{u, u + 1}) (P : Y.base), Nonempty (P ≅ P⟦(1 : ℤ)⟧) ∧ ¬ IsZero P := by
  have hA : ¬ IsZero (AddCommGrpCat.of (ULift.{u} ℤ)) := fun h ↦
    not_subsingleton (ULift.{u} ℤ) (AddCommGrpCat.subsingleton_of_isZero h)
  obtain ⟨P, e, hP⟩ := HomotopyCategory.exists_iso_shift_and_not_isZero hA
  exact ⟨TriangCat.of (HomotopyCategory AddCommGrpCat.{u} (.up ℤ)), P, e 1, hP⟩

/-- **[GL26, Appendix B]**, introduction: the containment of `Triang` in `Trans` is not full on
1-morphisms.  There are triangulated categories and a 1-morphism of categories with translation
between them that is isomorphic to no triangulated functor.

Source statement: $\mathbf{Triang}\subseteq\mathbf{Trans}\subseteq\mathbf{Cat}$, where the first
containment is full on $2$-morphisms, and none of the containments is full on $1$-morphisms.

This is the first containment; the 1-morphism is not even isomorphic to one in the image.  The
second is `Trans.CatWithTranslation.exists_forall_isEmpty_forget_map_iso`, and the first is full on
2-morphisms by `Triang.toCatWithTranslation_map₂_bijective`. -/
theorem exists_forall_isEmpty_toCatWithTranslation_map_iso :
    ∃ (X Y : TriangCat.{u, u + 1}) (g : toCatWithTranslation.obj X ⟶ toCatWithTranslation.obj Y),
      ∀ f : X ⟶ Y, IsEmpty (toCatWithTranslation.map f ≅ g) := by
  obtain ⟨Y, P, ⟨e⟩, hP⟩ := exists_iso_shift_and_not_isZero.{u}
  exact ⟨Y, Y, exists_forall_isEmpty_toCatWithTranslation_map_iso_of_iso_shift Y e hP⟩

end Triang

end FourierMukai.CategoricalPreliminaries
