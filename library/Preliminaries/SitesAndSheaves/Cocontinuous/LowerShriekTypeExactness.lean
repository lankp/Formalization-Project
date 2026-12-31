/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cocontinuous/LowerShriekTypeExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Values of left Kan extensions

## Main definitions

* `DCAG.Sites.LowerShriek.lanPointwise`: the left Kan extension of a functor is pointwise.
* `DCAG.Sites.LowerShriek.lanEvaluationIsoColim`: its value at `X`, as a colimit over the category
  of the morphisms from values of `L` to `X`.

## References

* [Stacks Project, Tag 00X4](https://stacks.math.columbia.edu/tag/00X4)
* [Stacks Project, Tag 002Y](https://stacks.math.columbia.edu/tag/002Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u vC vD uC uD

namespace DCAG.Sites.LowerShriek

/-- The left Kan extension of `G` along `L` is a pointwise left Kan extension. -/
noncomputable def lanPointwise
    {A : Type*} [Category A] {E : Type*} [Category E] {H : Type*} [Category H]
    (L : A ⥤ E) (G : A ⥤ H) (X : E)
    [∀ X : E, HasColimitsOfShape (CostructuredArrow L X) H]
    [∀ G : A ⥤ H, L.HasLeftKanExtension G] :
    (Functor.LeftExtension.mk (L.lan.obj G) (L.lanUnit.app G)).IsPointwiseLeftKanExtensionAt X :=
  Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension (F := G) _ (L.lanUnit.app G) X

/-- The value at `X` of the left Kan extension along `L` is the colimit over
`CostructuredArrow L X`, naturally in the functor that is extended. -/
noncomputable def lanEvaluationIsoColim
    {A : Type*} [Category A] {E : Type*} [Category E]
    (H : Type*) [Category H] (L : A ⥤ E) (X : E)
    [∀ X : E, HasColimitsOfShape (CostructuredArrow L X) H]
    [∀ G : A ⥤ H, L.HasLeftKanExtension G] :
    L.lan ⋙ (evaluation E H).obj X ≅
      (Functor.whiskeringLeft _ _ H).obj (CostructuredArrow.proj L X) ⋙ colim :=
  (NatIso.ofComponents (fun G ↦ (lanPointwise L G X).isoColimit.symm)
    (fun {G₁ G₂} φ ↦ by
      apply colimit.hom_ext
      intro T
      have h₂ := congr_app (L.lanUnit.naturality φ) T.left
      have hd := (L.lan.map φ).naturality T.hom
      dsimp at h₂ hd ⊢
      simp only [ι_colimMap_assoc, Functor.whiskerLeft_app,
        Functor.LeftExtension.IsPointwiseLeftKanExtensionAt.ι_isoColimit_inv,
        Functor.LeftExtension.IsPointwiseLeftKanExtensionAt.ι_isoColimit_inv_assoc,
        Functor.LeftExtension.mk_hom, Functor.LeftExtension.mk_right]
      rw [hd, ← Category.assoc ((L.lanUnit.app G₁).app T.left), ← h₂, Category.assoc]
      rfl)).symm

end DCAG.Sites.LowerShriek
