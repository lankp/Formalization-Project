/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Localization/RelocalizeFibreRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre

/-!
# The fibre over a section as a fibre product

Let `a : A ⟶ X` be a morphism of a category `C`, `α : F ⟶ G` a morphism of presheaves on `C/X` and
`β` a section of `G` over `A → X`. On `C/A` the fibre of `α` over `β` is the fibre product of the
restrictions of `F` and of the final presheaf over the restriction of `G`.

## Main definitions

* `CategoryTheory.OverShriek.pointOfSection`: the morphism from the final presheaf to the
  restriction of `G` that `β` gives.
* `CategoryTheory.OverShriek.fibreOfSectionToId`: the morphism from the fibre to the final presheaf.

## Main results

* `CategoryTheory.OverShriek.isPullback_fibreOfSectionι`: the square of these maps is cartesian.
-/

@[expose] public section

open CategoryTheory Opposite CategoryTheory.Limits

namespace CategoryTheory.OverShriek

universe v u

variable {C : Type u} [Category.{v} C] {X A : C} (a : A ⟶ X) {F G : (Over X)ᵒᵖ ⥤ Type v}

/-- The morphism `h_{A → A} ⟶ G|_{C/A}` that a section `β` of `G` over `A → X` gives: over `W` it is
the restriction of `β` to `W → A → X`. -/
def pointOfSection (β : yoneda.obj (Over.mk a) ⟶ G) :
    yoneda.obj (Over.mk (𝟙 A)) ⟶ (relocalizeRestrict a).obj G where
  app W := ↾fun _ ↦ β.app (op ((Over.map a).obj (unop W))) (overMapTautHom a (unop W))
  naturality W W' g := by
    ext _
    exact (congrArg (fun z ↦ β.app (op ((Over.map a).obj (unop W'))) z)
        (overMap_map_comp_overMapTautHom a g.unop)).symm.trans
      (NatTrans.naturality_apply β ((Over.map a).map g.unop).op
        (overMapTautHom a (unop W)))

/-- The morphism of `β` is that of the identity of `h_{A → X}` followed by the restriction of `β`.
-/
theorem pointOfSection_eq (β : yoneda.obj (Over.mk a) ⟶ G) :
    pointOfSection a β =
      pointOfSection a (𝟙 (yoneda.obj (Over.mk a))) ≫ (relocalizeRestrict a).map β :=
  rfl

variable (α : F ⟶ G) (β : yoneda.obj (Over.mk a) ⟶ G)

/-- The morphism from the fibre of `α` over `β` to the final presheaf `h_{A → A}` on `C/A`. -/
def fibreOfSectionToId : fibreOfSection a α β ⟶ yoneda.obj (Over.mk (𝟙 A)) where
  app W := ↾fun _ ↦ Over.homMk (unop W).hom (Category.comp_id (unop W).hom)
  naturality _ _ _ := by
    ext _
    exact Over.mkIdTerminal.hom_ext _ _

/-- The fibre of `α : F ⟶ G` over a section `β` of `G` over `A → X` is the fibre product of
`F|_{C/A}` and `h_{A → A}` over `G|_{C/A}`. -/
theorem isPullback_fibreOfSectionι :
    IsPullback (fibreOfSectionι a α β) (fibreOfSectionToId a α β)
      ((relocalizeRestrict a).map α) (pointOfSection a β) := by
  refine IsPullback.of_forall_isPullback_app fun W ↦ ?_
  rw [Limits.Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext s
    exact s.2
  · rintro s s' ⟨h, -⟩
    exact Subtype.ext h
  · intro s _ hs
    exact ⟨⟨s, hs⟩, rfl, Over.mkIdTerminal.hom_ext _ _⟩

end CategoryTheory.OverShriek
