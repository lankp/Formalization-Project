/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/PullbackStalk/ElementsColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Sites.Point.Basic

/-!
# Points of a site with isomorphic fibre functors

## Main definitions

* `CategoryTheory.CategoryOfElements.equivalenceOfNatIso`: the categories of elements of isomorphic
  functors are equivalent.
* `CategoryTheory.GrothendieckTopology.Point.presheafFiberIsoOfFiberIso`,
  `CategoryTheory.GrothendieckTopology.Point.sheafFiberIsoOfFiberIso`: points with isomorphic fibre
  functors have isomorphic stalk functors.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w v' u'

namespace CategoryTheory.CategoryOfElements

variable {C : Type v} [Category.{w} C] {P Q : C ⥤ Type u}

/-- Isomorphic functors to types have equivalent categories of elements. -/
def equivalenceOfNatIso (e : P ≅ Q) : P.Elements ≌ Q.Elements where
  functor := NatTrans.mapElements e.hom
  inverse := NatTrans.mapElements e.inv
  unitIso := NatIso.ofComponents (fun X ↦
    Functor.Elements.isoMk (Iso.refl X.obj) (by simp)) (by
      intro X Y f
      apply Functor.Elements.hom_ext
      simp)
  counitIso := NatIso.ofComponents (fun X ↦
    Functor.Elements.isoMk (Iso.refl X.obj) (by simp)) (by
      intro X Y f
      apply Functor.Elements.hom_ext
      simp)

end CategoryTheory.CategoryOfElements

namespace CategoryTheory.GrothendieckTopology.Point

open CategoryTheory CategoryTheory.Limits CategoryTheory.CategoryOfElements

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
    {A : Type u'} [Category.{v'} A] [HasColimitsOfSize.{u, u} A]

/-- Points of a site with isomorphic fibre functors have isomorphic stalk functors on presheaves. -/
def presheafFiberIsoOfFiberIso (Φ Ψ : Point.{u} J) (e : Φ.fiber ≅ Ψ.fiber) :
    Φ.presheafFiber (A := A) ≅ Ψ.presheafFiber :=
  Functor.isoWhiskerLeft
    ((Functor.whiskeringLeft Ψ.fiber.Elementsᵒᵖ Cᵒᵖ A).obj (Functor.Elements.π Ψ.fiber).op)
    (Functor.Final.colimIso (equivalenceOfNatIso e).op.functor)

/-- Points of a site with isomorphic fibre functors have isomorphic stalk functors on sheaves. -/
def sheafFiberIsoOfFiberIso (Φ Ψ : Point.{u} J) (e : Φ.fiber ≅ Ψ.fiber) :
    Φ.sheafFiber (A := A) ≅ Ψ.sheafFiber :=
  Functor.isoWhiskerLeft (sheafToPresheaf J A) (presheafFiberIsoOfFiberIso Φ Ψ e)

/-- `presheafFiberIsoOfFiberIso` maps the germ of a section at `v` to its germ at the image of `v`.
-/
theorem toPresheafFiber_presheafFiberIsoOfFiberIso (Φ Ψ : Point.{u} J)
    (e : Φ.fiber ≅ Ψ.fiber) (P : Cᵒᵖ ⥤ A) (V : C) (v : Φ.fiber.obj V) :
    Φ.toPresheafFiber V v P ≫ (presheafFiberIsoOfFiberIso Φ Ψ e (A := A)).hom.app P =
      Ψ.toPresheafFiber V (e.hom.app V v) P :=
  Functor.Final.ι_colimitIso_hom (equivalenceOfNatIso e).op.functor
    ((Functor.Elements.π Ψ.fiber).op ⋙ P) (Opposite.op (Φ.fiber.elementsMk V v))

/-- The inverse of `presheafFiberIsoOfFiberIso` maps the germ of a section at `y` to its germ at the
inverse image of `y`. -/
theorem toPresheafFiber_presheafFiberIsoOfFiberIso_inv (Φ Ψ : Point.{u} J)
    (e : Φ.fiber ≅ Ψ.fiber) (P : Cᵒᵖ ⥤ A) (V : C) (y : Ψ.fiber.obj V) :
    Ψ.toPresheafFiber V y P ≫ (presheafFiberIsoOfFiberIso Φ Ψ e (A := A)).inv.app P =
      Φ.toPresheafFiber V (e.inv.app V y) P := by
  have h := toPresheafFiber_presheafFiberIsoOfFiberIso Φ Ψ e P V (e.inv.app V y)
  have hy : e.hom.app V (e.inv.app V y) = y :=
    congrFun (congrArg (fun k ↦ (ConcreteCategory.hom k : _ → _))
      (NatTrans.congr_app e.inv_hom_id V)) y
  rw [hy] at h
  rw [← h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

end CategoryTheory.GrothendieckTopology.Point
