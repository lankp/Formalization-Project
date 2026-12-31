/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Localization/RelocalizeFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Localization.Relocalize

/-!
# The fibre of a morphism of presheaves over a section

Let `a : A ⟶ X` be a morphism of a category `C`, `α : F ⟶ G` a morphism of presheaves on `C/X` and
`β : h_{A → X} ⟶ G` a section of `G` over `A → X`. The fibre of `α` over `β` is the presheaf on
`C/A` whose sections over `W` are the `s` in `F(W → A → X)` such that `α(s)` is the restriction of
`β`.

## Main definitions

* `CategoryTheory.OverShriek.overMapTautHom`: the morphism `(W → A → X) ⟶ (A → X)` of `C/X`.
* `CategoryTheory.OverShriek.fibreOfSection`: the fibre of `α` over `β`.
* `CategoryTheory.OverShriek.fibreOfSectionι`: its inclusion in the restriction of `F` to `C/A`.
-/

@[expose] public section

open CategoryTheory Opposite CategoryTheory.Limits

namespace CategoryTheory.OverShriek

universe v u

variable {C : Type u} [Category.{v} C] {X A : C} (a : A ⟶ X)

/-- The morphism `(W → A → X) ⟶ (A → X)` of `C/X` given by the structure morphism of an object `W`
of `C/A`. -/
def overMapTautHom (W : Over A) : (Over.map a).obj W ⟶ Over.mk a :=
  Over.homMk W.hom rfl

/-- The morphism of `C` underlying `overMapTautHom a W` is the structure morphism of `W`. -/
@[simp] theorem overMapTautHom_left (W : Over A) : (overMapTautHom a W).left = W.hom := rfl

/-- The morphisms `(W → A → X) ⟶ (A → X)` are compatible with the morphisms of `C/A`. -/
theorem overMap_map_comp_overMapTautHom {W W' : Over A} (g : W' ⟶ W) :
    (Over.map a).map g ≫ overMapTautHom a W = overMapTautHom a W' :=
  Over.OverMorphism.ext (Over.w g)

variable {F G : (Over X)ᵒᵖ ⥤ Type v} (α : F ⟶ G) (β : yoneda.obj (Over.mk a) ⟶ G)

/-- The fibre of `α : F ⟶ G` over a section `β` of `G` over `A → X`, a presheaf on `C/A`: its
sections over `W` are the sections of `F` over `W → A → X` with image the restriction of `β`. -/
def fibreOfSection : (Over A)ᵒᵖ ⥤ Type v where
  obj W := {s : F.obj (op ((Over.map a).obj (unop W))) //
    α.app (op ((Over.map a).obj (unop W))) s =
      β.app (op ((Over.map a).obj (unop W))) (overMapTautHom a (unop W))}
  map {W W'} g := ↾fun s ↦ ⟨F.map ((Over.map a).map g.unop).op s.1, by
    have h1 := NatTrans.naturality_apply α ((Over.map a).map g.unop).op s.1
    have h2 := NatTrans.naturality_apply β ((Over.map a).map g.unop).op
      (overMapTautHom a (unop W))
    rw [h1, s.2, ← h2]
    exact congrArg (fun z ↦ β.app (op ((Over.map a).obj (unop W'))) z)
      (overMap_map_comp_overMapTautHom a g.unop)⟩
  map_id W := by
    ext s
    have key : F.map ((Over.map a).map (𝟙 (unop W))).op s.1 = s.1 := by
      rw [(Over.map a).map_id, op_id]
      exact F.map_id_apply _ s.1
    exact key
  map_comp {W W' W''} g h := by
    ext s
    have key : F.map ((Over.map a).map (h.unop ≫ g.unop)).op s.1 =
        F.map ((Over.map a).map h.unop).op (F.map ((Over.map a).map g.unop).op s.1) := by
      rw [(Over.map a).map_comp, op_comp]
      exact F.map_comp_apply _ _ s.1
    exact key

/-- The restriction maps of the fibre are those of `F`. -/
@[simp] theorem fibreOfSection_map_val {W W' : (Over A)ᵒᵖ} (g : W ⟶ W')
    (s : (fibreOfSection a α β).obj W) :
    ((fibreOfSection a α β).map g s).1 = F.map ((Over.map a).map g.unop).op s.1 :=
  rfl

/-- The inclusion of the fibre of `α` over `β` in the restriction of `F` to `C/A`. -/
def fibreOfSectionι : fibreOfSection a α β ⟶ (relocalizeRestrict a).obj F where
  app _ := ↾fun s ↦ s.1
  naturality _ _ _ := rfl

end CategoryTheory.OverShriek
