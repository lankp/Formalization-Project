/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Preliminaries.Tags.Attribute
public import TriangulatedCategories.Defs

/-!
# The right mate of a natural transformation

For adjunctions `adj : F ⊣ G` and `adj' : F' ⊣ G'`, a natural transformation `α : H ⋙ F' ⟶ F ⋙ K`
(`F'H ⟶ KF` in the usual notation) has the right mate `mate adj adj' α : G ⋙ H ⟶ K ⋙ G'`
(`HG ⟶ G'K`), given by the unit of `adj'` and the counit of `adj` ([GL26, Lemma 7.2 (2),
Definition 7.3]).  If both adjunctions are adjoint equivalences, `α` is an isomorphism if and only
if its mate is ([GL26, Lemma 7.11 (2)]).  The statements in an arbitrary 2-category are in
`library/TriangulatedCategories/Mates/Bicategory.lean`.

## Main definitions

* `DCAG.CategoricalPreliminaries.mate`: the right mate, by the unit-counit formula
  `(G'Kε) ∘ (G'αG) ∘ (η'HG)` (defined in `library/TriangulatedCategories/Defs.lean`).

## Main results

* `DCAG.CategoricalPreliminaries.mate_eq_mateEquiv`: `mate adj adj' α` is Mathlib's
  `mateEquiv adj adj' α`.
* `DCAG.CategoricalPreliminaries.mate_app`: its components, `η' ≫ G'(α) ≫ G'K(ε)`.
* `DCAG.CategoricalPreliminaries.isIso_mate`,
  `DCAG.CategoricalPreliminaries.isIso_of_isIso_mate`,
  `DCAG.CategoricalPreliminaries.isIso_mate_iff`: the mate of an
  isomorphism is an isomorphism when the unit of `adj'` and the counit of `adj` are, and conversely
  when the unit of `adj` and the counit of `adj'` are.

## Implementation notes

The bijection between the transformations `F'H ⟶ KF` and `HG ⟶ G'K` is Mathlib's
`CategoryTheory.mateEquiv adj adj'`, and the left mate is its inverse `(mateEquiv adj adj').symm`.
`mate` is the function underlying it, kept as a definition because statements on base change maps
of algebraic spaces are written with it.

## References

* [GL26, Lemma 7.2 (2), Definition 7.3, Lemma 7.11 (2)]

## Tags

mate, adjunction, base change
-/

public section

namespace DCAG.CategoricalPreliminaries

open CategoryTheory CategoryTheory.Functor

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {B : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} B]
  {F : C ⥤ D} {G : D ⥤ C} {F' : E ⥤ B} {G' : B ⥤ E}
  {H : C ⥤ E} {K : D ⥤ B}

/-- `mate` is the function underlying Mathlib's mate bijection `mateEquiv`. -/
theorem mate_eq_mateEquiv (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K) :
    mate adj adj' α = mateEquiv adj adj' α := rfl

/-- The components of the right mate: the unit of `adj'`, then `G'` of `α`, then `G' K` of the
counit of `adj`. -/
@[simp]
theorem mate_app (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K) (d : D) :
    (mate adj adj' α).app d =
      adj'.unit.app (H.obj (G.obj d)) ≫
        G'.map (α.app (G.obj d)) ≫ G'.map (K.map (adj.counit.app d)) := by
  simp [mate_eq_mateEquiv]

/-! ### Mates of isomorphisms -/

/-- **Lemma 7.11(2)** (`lem:when_mate_correspondence_preserves_isos`) for functors, from `α` to
its mate: if the unit of `adj'` and the counit of `adj` are isomorphisms, then the mate of an
isomorphism is an isomorphism.  (Only these two of the four units and counits occur in the
formula for the right mate.) -/
theorem isIso_mate (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K) [IsIso α]
    [IsIso adj'.unit] [IsIso adj.counit] : IsIso (mate adj adj' α) := by
  have (d : D) : IsIso ((mate adj adj' α).app d) := by
    rw [mate_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- **Lemma 7.11(2)** (`lem:when_mate_correspondence_preserves_isos`) for functors, from the mate
to `α`: if the unit of `adj` and the counit of `adj'` are isomorphisms, then `α` is an isomorphism
as soon as its mate is.  (Only these two occur in the formula for the left mate.) -/
theorem isIso_of_isIso_mate (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K)
    [IsIso adj.unit] [IsIso adj'.counit] [IsIso (mate adj adj' α)] : IsIso α := by
  rw [← (mateEquiv adj adj').symm_apply_apply α, ← mate_eq_mateEquiv, mateEquiv_symm_apply]
  infer_instance

/-- **Lemma 7.11(2)** (`lem:when_mate_correspondence_preserves_isos`) for functors: if both
adjunctions are adjoint equivalences, the mate correspondence preserves and reflects
isomorphisms. -/
@[paper GL26 "lem:when_mate_correspondence_preserves_isos2" "for functors"]
theorem isIso_mate_iff (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K)
    [IsIso adj.unit] [IsIso adj.counit] [IsIso adj'.unit] [IsIso adj'.counit] :
    IsIso (mate adj adj' α) ↔ IsIso α :=
  ⟨fun _ ↦ isIso_of_isIso_mate adj adj' α, fun _ ↦ isIso_mate adj adj' α⟩

end DCAG.CategoricalPreliminaries
