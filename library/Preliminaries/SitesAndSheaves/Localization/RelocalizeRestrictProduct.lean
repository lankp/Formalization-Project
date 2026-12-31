/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Localization/RelocalizeRestrictProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Preliminaries.SitesAndSheaves.Localization.Relocalize

/-!
# The extension of a restriction is a product

Let `f : V ⟶ U` be a morphism of a category `C`. For a presheaf `F` on `C/U`, the extension to
`C/U` of its restriction to `C/V` is the product of `F` with the presheaf represented by `V → U`.

## Main definitions

* `CategoryTheory.OverShriek.relocalizeRestrictIsoProduct`: this isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.OverShriek

universe v u

variable {C : Type u} [Category.{v} C] {U V : C} (f : V ⟶ U)

/-- A morphism `α : W ⟶ (V → U)` of `C/U` identifies `W` with the composite of `α` and `V → U`. -/
def overMkIsoOfFactorization {W : Over U} (α : W ⟶ Over.mk f) :
    Over.mk (α.left ≫ f) ≅ W :=
  Over.isoMk (Iso.refl _) (by simpa using (Over.w α).symm)

/-- A section over `W` of the extension of the restriction of `F` is a morphism `W ⟶ (V → U)` and a
section of `F` over `W`. -/
def relocalizeRestrictEquiv (F : (Over U)ᵒᵖ ⥤ Type v) (W : (Over U)ᵒᵖ) :
    ((relocalizePresheafFunctor f).obj ((relocalizeRestrict f).obj F)).obj W ≃
      (W.unop ⟶ Over.mk f) × F.obj W where
  toFun p := (Over.homMk p.1.1 p.2,
    F.map (overMkIsoOfFactorization f (Over.homMk p.1.1 p.2)).inv.op p.1.2)
  invFun p := ⟨⟨p.1.left, F.map (overMkIsoOfFactorization f p.1).hom.op p.2⟩, Over.w p.1⟩
  left_inv p := Subtype.ext (Sigma.ext rfl (heq_of_eq
    (F.map_inv_hom'_apply (overMkIsoOfFactorization f (Over.homMk p.1.1 p.2)).op p.1.2)))
  right_inv p := Prod.ext (Over.OverMorphism.ext rfl)
    (F.map_inv_hom'_apply (overMkIsoOfFactorization f p.1).symm.op p.2)

/-- The sections of `relocalizeRestrictEquiv` are compatible with restriction. -/
lemma relocalizeRestrictEquiv_map (F : (Over U)ᵒᵖ ⥤ Type v) {W W' : (Over U)ᵒᵖ} (g : W ⟶ W')
    (p : ((relocalizePresheafFunctor f).obj ((relocalizeRestrict f).obj F)).obj W) :
    relocalizeRestrictEquiv f F W' (((relocalizePresheafFunctor f).obj
        ((relocalizeRestrict f).obj F)).map g p) =
      (g.unop ≫ (relocalizeRestrictEquiv f F W p).1,
        F.map g (relocalizeRestrictEquiv f F W p).2) := by
  obtain ⟨⟨ψ, s⟩, hψ⟩ := p
  refine Prod.ext (Over.OverMorphism.ext rfl) ?_
  let α : W.unop ⟶ Over.mk f := Over.homMk ψ hψ
  let t : Over.mk (g.unop.left ≫ ψ) ⟶ Over.mk ψ := Over.homMk g.unop.left rfl
  have h : (overMkIsoOfFactorization f (g.unop ≫ α)).inv ≫ (Over.map f).map t =
      g.unop ≫ (overMkIsoOfFactorization f α).inv :=
    Over.OverMorphism.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
  exact (F.map_comp_apply _ _ s).symm.trans
    ((congrArg (fun k : W'.unop ⟶ Over.mk (ψ ≫ f) ↦ F.map k.op s) h).trans
      (F.map_comp_apply _ _ s))

/-- For a presheaf `F` on `C/U`, the extension along `f : V ⟶ U` of the restriction of `F` to
`C/V` is the product of the presheaf represented by `V → U` with `F`. -/
noncomputable def relocalizeRestrictIsoProduct (F : (Over U)ᵒᵖ ⥤ Type v) :
    (relocalizePresheafFunctor f).obj ((relocalizeRestrict f).obj F) ≅
      yoneda.obj (Over.mk f) ⨯ F :=
  NatIso.ofComponents (fun W ↦ (relocalizeRestrictEquiv f F W).toIso) (fun g ↦
    ConcreteCategory.hom_ext _ _ fun p ↦ relocalizeRestrictEquiv_map f F g p) ≪≫
    (FunctorToTypes.binaryProductIso (yoneda.obj (Over.mk f)) F).symm

end CategoryTheory.OverShriek
