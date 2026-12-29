/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Resolving a directed colimit by coproducts

Let `F` be a functor from a preorder `I` to a category with coproducts.  The coproducts
`G β = ∐_{α ≤ β} F α` form a functor `CategoryTheory.Limits.initialSigma F` with a map to `F` that
is a split epimorphism at each `β`, and the colimit of `G` is the coproduct of all `F α`.

## Main definitions

* `CategoryTheory.Limits.initialSigma F`: the functor `β ↦ ∐_{α ≤ β} F α`.
* `CategoryTheory.Limits.initialSigmaπ F`: the map to `F`.

## Main results

* `CategoryTheory.Limits.initialSigmaCoconeIsColimit`: its colimit is `∐ F α`.
* `CategoryTheory.Limits.isSplitEpi_initialSigmaπ_app`: the map to `F` is split epi at each index.

## Tags

directed colimit, coproduct, resolution
-/

@[expose] public section

universe w v u

namespace CategoryTheory.Limits

variable {I : Type w} [Preorder I] {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] (F : I ⥤ C)

noncomputable section

/-- The functor `β ↦ ∐_{α ≤ β} F α` of a functor `F` on a preorder. -/
def initialSigma : I ⥤ C where
  obj β := ∐ fun α : Set.Iic β ↦ F.obj α.1
  map {β γ} f := Sigma.desc fun α ↦
    Sigma.ι (fun α : Set.Iic γ ↦ F.obj α.1) ⟨α.1, α.2.trans (leOfHom f)⟩
  map_id β := Sigma.hom_ext _ _ fun α ↦ by simp
  map_comp f g := Sigma.hom_ext _ _ fun α ↦ by simp

/-- The inclusion of the summand `F α` in `∐_{α ≤ β} F α`. -/
def initialSigmaι {α β : I} (h : α ≤ β) : F.obj α ⟶ (initialSigma F).obj β :=
  Sigma.ι (fun α : Set.Iic β ↦ F.obj α.1) ⟨α, h⟩

/-- Two morphisms out of `∐_{α ≤ β} F α` are equal if they agree on the summand `F α` for every
`α ≤ β`. -/
@[ext]
theorem initialSigma_hom_ext {β : I} {X : C} {f g : (initialSigma F).obj β ⟶ X}
    (h : ∀ (α : I) (hα : α ≤ β), initialSigmaι F hα ≫ f = initialSigmaι F hα ≫ g) : f = g :=
  Sigma.hom_ext _ _ fun α ↦ h α.1 α.2

/-- For `α ≤ β ≤ γ`, the transition map `∐_{α ≤ β} F α ⟶ ∐_{α ≤ γ} F α` sends the summand `F α`
identically to the summand `F α`. -/
@[reassoc (attr := simp)]
theorem initialSigmaι_map {α β γ : I} (h : α ≤ β) (f : β ⟶ γ) :
    initialSigmaι F h ≫ (initialSigma F).map f = initialSigmaι F (h.trans (leOfHom f)) :=
  Sigma.ι_comp_desc _ _

/-- The map `∐_{α ≤ β} F α ⟶ X` given by maps `F α ⟶ X`. -/
def initialSigmaDesc {β : I} {X : C} (f : ∀ α, α ≤ β → (F.obj α ⟶ X)) :
    (initialSigma F).obj β ⟶ X :=
  Sigma.desc fun α ↦ f α.1 α.2

/-- The morphism `∐_{α ≤ β} F α ⟶ X` given by a family of morphisms `F α ⟶ X` restricts to the
member of index `α` of the family on the summand `F α`. -/
@[reassoc (attr := simp)]
theorem initialSigmaι_desc {α β : I} (h : α ≤ β) {X : C} (f : ∀ α, α ≤ β → (F.obj α ⟶ X)) :
    initialSigmaι F h ≫ initialSigmaDesc F f = f α h :=
  Sigma.ι_comp_desc _ _

/-- The map `∐_{α ≤ β} F α ⟶ F β` given by the maps of `F`. -/
def initialSigmaπ : initialSigma F ⟶ F where
  app β := initialSigmaDesc F fun _ h ↦ F.map (homOfLE h)
  naturality β γ f := initialSigma_hom_ext F fun α h ↦ by
    rw [initialSigmaι_map_assoc, initialSigmaι_desc, initialSigmaι_desc_assoc, ← F.map_comp]
    exact congrArg F.map (Subsingleton.elim _ _)

/-- The map `∐_{α ≤ β} F α ⟶ F β` restricts on the summand `F α` to the map `F α ⟶ F β` of the
functor `F`. -/
@[reassoc (attr := simp)]
theorem initialSigmaι_π {α β : I} (h : α ≤ β) :
    initialSigmaι F h ≫ (initialSigmaπ F).app β = F.map (homOfLE h) :=
  initialSigmaι_desc F h fun _ h ↦ F.map (homOfLE h)

/-- The map `∐_{α ≤ β} F α ⟶ F β` is a split epimorphism, by the summand `F β`. -/
theorem isSplitEpi_initialSigmaπ_app (β : I) : IsSplitEpi ((initialSigmaπ F).app β) :=
  ⟨⟨⟨initialSigmaι F le_rfl, (initialSigmaι_π F _).trans (F.map_id β)⟩⟩⟩

/-- The coproduct of all `F α` as a cocone over `β ↦ ∐_{α ≤ β} F α`. -/
def initialSigmaCocone : Cocone (initialSigma F) where
  pt := ∐ F.obj
  ι :=
    { app β := initialSigmaDesc F fun α _ ↦ Sigma.ι F.obj α
      naturality β γ f := initialSigma_hom_ext F fun α h ↦ by
        rw [initialSigmaι_map_assoc, initialSigmaι_desc]
        exact (initialSigmaι_desc F h fun α _ ↦ Sigma.ι F.obj α).symm.trans
          (congrArg (initialSigmaι F h ≫ ·) (Category.comp_id _).symm) }

/-- The summand `F α` of `∐_{α ≤ β} F α` maps to the summand `F α` of `∐ F α`. -/
@[reassoc (attr := simp)]
theorem initialSigmaι_cocone {α β : I} (h : α ≤ β) :
    initialSigmaι F h ≫ (initialSigmaCocone F).ι.app β = Sigma.ι F.obj α :=
  initialSigmaι_desc F h fun α _ ↦ Sigma.ι F.obj α

/-- The colimit of `β ↦ ∐_{α ≤ β} F α` is the coproduct of all `F α`. -/
def initialSigmaCoconeIsColimit : IsColimit (initialSigmaCocone F) where
  desc s := Sigma.desc fun α ↦ initialSigmaι F (le_refl α) ≫ s.ι.app α
  fac s β := initialSigma_hom_ext F fun α h ↦
    (initialSigmaι_cocone_assoc F h (Sigma.desc _)).trans ((Sigma.ι_comp_desc _ α).trans (by
      rw [← s.w (homOfLE h), initialSigmaι_map_assoc]))
  uniq s m hm := Sigma.hom_ext _ _ fun α ↦
    ((initialSigmaι_cocone_assoc F (le_refl α) m).symm.trans
      (congrArg (initialSigmaι F (le_refl α) ≫ ·) (hm α))).trans
        (Sigma.ι_comp_desc (fun α ↦ initialSigmaι F (le_refl α) ≫ s.ι.app α) α).symm

end

end CategoryTheory.Limits
