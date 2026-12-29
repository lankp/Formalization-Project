/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/PullbackStalk/ElementsColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Colimits over a category of elements, and isomorphisms of the indexing functor

Let `P, Q : C ⥤ Type u` be isomorphic functors. Their categories of elements are then
equivalent, and the equivalence commutes with the projections to `C` on the nose. Since an
equivalence is final, the colimit of a presheaf `F` on `C` restricted along the projection from
`P.Elements` agrees with the colimit of its restriction along the projection from `Q.Elements`.
Assembling these over all `F` gives an isomorphism of the "stalk" functors
`(whiskeringLeft _ _ _).obj (Functor.Elements.π _).op ⋙ colim`, and restricting along
`sheafToPresheaf` gives the corresponding statement for sheaves. In particular two points of a
site with isomorphic fibre functors have isomorphic fibre functors on presheaves and on sheaves.

## Main definitions

* `CategoryTheory.CategoryOfElements.equivalenceOfNatIso` — the equivalence of categories of
  elements.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w v' u'

namespace CategoryTheory.CategoryOfElements

variable {C : Type v} [Category.{w} C] {P Q : C ⥤ Type u}

/-- An isomorphism of functors to types induces an equivalence of their categories of
elements. -/
public def equivalenceOfNatIso (e : P ≅ Q) : P.Elements ≌ Q.Elements where
  functor := NatTrans.mapElements e.hom
  inverse := NatTrans.mapElements e.inv
  unitIso := NatIso.ofComponents (fun X =>
    Functor.Elements.isoMk (Iso.refl X.obj) (by simp)) (by
      intro X Y f
      apply Functor.Elements.hom_ext
      simp)
  counitIso := NatIso.ofComponents (fun X =>
    Functor.Elements.isoMk (Iso.refl X.obj) (by simp)) (by
      intro X Y f
      apply Functor.Elements.hom_ext
      simp)

end CategoryTheory.CategoryOfElements

/-! ### Two points with isomorphic fibres have isomorphic fibre functors -/

namespace CategoryTheory.GrothendieckTopology.Point

open CategoryTheory CategoryTheory.Limits CategoryTheory.CategoryOfElements

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
    {A : Type u'} [Category.{v'} A] [HasColimitsOfSize.{u, u} A]

/-- Two points of a site with isomorphic fibre functors have isomorphic fibre functors on
presheaves. -/
public def presheafFiberIsoOfFiberIso (Φ Ψ : Point.{u} J) (e : Φ.fiber ≅ Ψ.fiber) :
    Φ.presheafFiber (A := A) ≅ Ψ.presheafFiber :=
  Functor.isoWhiskerLeft
    ((Functor.whiskeringLeft Ψ.fiber.Elementsᵒᵖ Cᵒᵖ A).obj (Functor.Elements.π Ψ.fiber).op)
    (Functor.Final.colimIso (equivalenceOfNatIso e).op.functor)

/-- Two points of a site with isomorphic fibre functors have isomorphic fibre functors on
sheaves. -/
public def sheafFiberIsoOfFiberIso (Φ Ψ : Point.{u} J) (e : Φ.fiber ≅ Ψ.fiber) :
    Φ.sheafFiber (A := A) ≅ Ψ.sheafFiber :=
  Functor.isoWhiskerLeft (sheafToPresheaf J A) (presheafFiberIsoOfFiberIso Φ Ψ e)

/-- The comparison of fibre functors induced by an isomorphism of fibre functors carries the germ
of a section at a lift of the one point to its germ at the corresponding lift of the other. -/
public theorem toPresheafFiber_presheafFiberIsoOfFiberIso (Φ Ψ : Point.{u} J)
    (e : Φ.fiber ≅ Ψ.fiber) (P : Cᵒᵖ ⥤ A) (V : C) (v : Φ.fiber.obj V) :
    Φ.toPresheafFiber V v P ≫ (presheafFiberIsoOfFiberIso Φ Ψ e (A := A)).hom.app P =
      Ψ.toPresheafFiber V (e.hom.app V v) P :=
  Functor.Final.ι_colimitIso_hom (equivalenceOfNatIso e).op.functor
    ((Functor.Elements.π Ψ.fiber).op ⋙ P) (Opposite.op (Φ.fiber.elementsMk V v))

/-- `CategoryTheory.GrothendieckTopology.Point.toPresheafFiber_presheafFiberIsoOfFiberIso` for
the inverse comparison. -/
public theorem toPresheafFiber_presheafFiberIsoOfFiberIso_inv (Φ Ψ : Point.{u} J)
    (e : Φ.fiber ≅ Ψ.fiber) (P : Cᵒᵖ ⥤ A) (V : C) (y : Ψ.fiber.obj V) :
    Ψ.toPresheafFiber V y P ≫ (presheafFiberIsoOfFiberIso Φ Ψ e (A := A)).inv.app P =
      Φ.toPresheafFiber V (e.inv.app V y) P := by
  have h := toPresheafFiber_presheafFiberIsoOfFiberIso Φ Ψ e P V (e.inv.app V y)
  have hy : e.hom.app V (e.inv.app V y) = y :=
    congrFun (congrArg (fun k => (ConcreteCategory.hom k : _ → _))
      (NatTrans.congr_app e.inv_hom_id V)) y
  rw [hy] at h
  rw [← h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

end CategoryTheory.GrothendieckTopology.Point

end
