/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Point/OpensPointFiberStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Points
public import Mathlib.Topology.Sheaves.Stalks

/-!
# Stalks as fibres at points of the site of open sets

Let `x` be a point of a topological space `X`. The fibre of a presheaf on `X` at the point of the
site of open sets given by `x` is its stalk at `x`.

## Main definitions

* `Opens.pointFiberStalkIso`: this isomorphism, with `Opens.pointFiberStalkHom` and
  `Opens.pointFiberStalkInv` the morphisms.

## Main results

* `Opens.toPresheafFiber_pointFiberStalkHom`, `Opens.germ_pointFiberStalkInv`: it is compatible
  with germs.
* `Opens.pointFiberStalkIso_natural`: it is natural in the presheaf.

## References

* [Stacks Project, Tag 00Y3](https://stacks.math.columbia.edu/tag/00Y3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe v u

namespace Opens

variable {C : Type u} [Category.{v} C] [HasColimits C] {X : TopCat.{v}} (x : X)

/-- The morphism from the fibre of a presheaf at the point of `x` to its stalk at `x`. -/
def pointFiberStalkHom (F : X.Presheaf C) :
    (pointGrothendieckTopology x).presheafFiber.obj F ⟶ F.stalk x :=
  (pointGrothendieckTopology x).presheafFiberDesc (fun U hU ↦ F.germ U x hU.down.down)
    (fun _ _ g _ ↦ F.germ_res g x _)

/-- The morphism from the fibre to the stalk sends the germ of a section to its germ. -/
@[reassoc (attr := simp)]
theorem toPresheafFiber_pointFiberStalkHom (F : X.Presheaf C) (U : Opens X)
    (hU : (pointGrothendieckTopology x).fiber.obj U) :
    (pointGrothendieckTopology x).toPresheafFiber U hU F ≫ pointFiberStalkHom x F =
      F.germ U x hU.down.down := by
  simp [pointFiberStalkHom]

/-- The morphism from the stalk of a presheaf at `x` to its fibre at the point of `x`. -/
def pointFiberStalkInv (F : X.Presheaf C) :
    F.stalk x ⟶ (pointGrothendieckTopology x).presheafFiber.obj F :=
  colimit.desc _
    (Cocone.mk ((pointGrothendieckTopology x).presheafFiber.obj F)
      { app := fun U ↦
          (pointGrothendieckTopology x).toPresheafFiber (unop U).1 ⟨⟨(unop U).2⟩⟩ F
        naturality := fun _ V g ↦
          ((pointGrothendieckTopology x).toPresheafFiber_w
            ((OpenNhds.inclusion x).map g.unop) ⟨⟨(unop V).2⟩⟩ F).trans
              (Category.comp_id _).symm })

/-- The morphism from the stalk to the fibre sends the germ of a section to its germ. -/
@[reassoc (attr := simp)]
theorem germ_pointFiberStalkInv (F : X.Presheaf C) (U : Opens X) (hx : x ∈ U) :
    F.germ U x hx ≫ pointFiberStalkInv x F =
      (pointGrothendieckTopology x).toPresheafFiber U ⟨⟨hx⟩⟩ F := by
  apply colimit.ι_desc

/-- The fibre of a presheaf at the point of the site of open sets given by `x` is its stalk at `x`.
-/
@[simps]
def pointFiberStalkIso (F : X.Presheaf C) :
    (pointGrothendieckTopology x).presheafFiber.obj F ≅ F.stalk x where
  hom := pointFiberStalkHom x F
  inv := pointFiberStalkInv x F
  hom_inv_id := by
    refine (pointGrothendieckTopology x).presheafFiber_hom_ext fun U hU ↦ ?_
    rw [toPresheafFiber_pointFiberStalkHom_assoc, germ_pointFiberStalkInv]
    exact (Category.comp_id _).symm
  inv_hom_id := by
    refine TopCat.Presheaf.stalk_hom_ext F fun U hx ↦ ?_
    rw [germ_pointFiberStalkInv_assoc]
    exact (toPresheafFiber_pointFiberStalkHom x F U ⟨⟨hx⟩⟩).trans (Category.comp_id _).symm

/-- The isomorphism from the fibre to the stalk is natural in the presheaf. -/
theorem pointFiberStalkIso_natural {F G : X.Presheaf C} (f : F ⟶ G) :
    (pointGrothendieckTopology x).presheafFiber.map f ≫ pointFiberStalkHom x G =
      pointFiberStalkHom x F ≫ (TopCat.Presheaf.stalkFunctor C x).map f :=
  (pointGrothendieckTopology x).presheafFiber_hom_ext fun U hU ↦
    (((pointGrothendieckTopology x).toPresheafFiber_naturality_assoc f U hU
          (pointFiberStalkHom x G)).trans
        (congrArg (fun g ↦ f.app (op U) ≫ g)
          (toPresheafFiber_pointFiberStalkHom x G U hU))).trans
      ((TopCat.Presheaf.stalkFunctor_map_germ U x hU.down.down f).symm.trans
        (toPresheafFiber_pointFiberStalkHom_assoc x F U hU
          ((TopCat.Presheaf.stalkFunctor C x).map f)).symm)

end Opens
