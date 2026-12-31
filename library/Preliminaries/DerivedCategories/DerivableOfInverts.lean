/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/DerivableOfInverts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.DefinedAt

/-!
# The right derived functor of a functor that inverts the given morphisms

Let `F` be a functor that inverts a class `W` of morphisms containing the identities. Then the right
derived functor of `F` is defined at every object `X`, with the value `F(X)`.

## Main definitions

* `CategoryTheory.Functor.valueCoconeOfInverts`: the cocone with vertex `F(X)` over the diagram
  `(X ⟶ X') ↦ F(X')` of the morphisms in `W` from `X`.
* `CategoryTheory.Functor.IsRightDerivedValueAt.isoObjOfInverts`: every value of the right derived
  functor at `X` is isomorphic to `F(X)`.

## Main results

* `CategoryTheory.Functor.isRightDerivedValueAt_valueCoconeOfInverts`: the cocone is a value of the
  right derived functor at `X`.

## References

* [Stacks Project, Tag 05S9](https://stacks.math.columbia.edu/tag/05S9)
* [Stacks Project, Tag 05SV](https://stacks.math.columbia.edu/tag/05SV)
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {D : Type u₁} [Category.{v₁} D] {D' : Type u₂} [Category.{v₂} D']

/-- Let `F` invert `W`. The cocone with vertex `F(X)` over the diagram `(s : X ⟶ X') ↦ F(X')` of the
morphisms in `W` from `X`, given by the inverses of `F(s)`. -/
noncomputable def valueCoconeOfInverts (F : D ⥤ D') (W : MorphismProperty D)
    (hW : W.IsInvertedBy F) (X : D) :
    Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F) where
  pt := F.obj X
  ι :=
    { app s := (@asIso _ _ _ _ (F.map s.hom) (hW s.hom s.prop)).inv
      naturality := by
        intro s t u
        have h₁ := hW s.hom s.prop
        have h₂ := hW t.hom t.prop
        dsimp
        rw [Category.comp_id, IsIso.comp_inv_eq, IsIso.eq_inv_comp, ← F.map_comp,
          MorphismProperty.Under.w u] }

/-- The vertex of the cocone is `F(X)`. -/
@[simp]
lemma valueCoconeOfInverts_pt (F : D ⥤ D') (W : MorphismProperty D)
    (hW : W.IsInvertedBy F) (X : D) : (valueCoconeOfInverts F W hW X).pt = F.obj X :=
  rfl

variable (F : D ⥤ D') (W : MorphismProperty D) [W.ContainsIdentities]

/-- If `F` inverts `W`, then `F(X)` is a value of the right derived functor of `F` at `X`. -/
theorem isRightDerivedValueAt_valueCoconeOfInverts (hW : W.IsInvertedBy F) (X : D) :
    F.IsRightDerivedValueAt W X (valueCoconeOfInverts F W hW X) := by
  refine ⟨MorphismProperty.Under.mk ⊤ (𝟙 X) (W.id_mem X), 𝟙 _, ?_, fun s ↦ ?_⟩
  · have h := hW (𝟙 X) (W.id_mem X)
    change 𝟙 _ ≫ (@asIso _ _ _ _ (F.map (𝟙 X)) h).inv = 𝟙 _
    simp
  · refine ⟨s, 𝟙 s, MorphismProperty.Under.homMk s.hom (by simp), ?_⟩
    have h₁ := hW s.hom s.prop
    change F.map (𝟙 s.right) = (@asIso _ _ _ _ (F.map s.hom) h₁).inv ≫ 𝟙 _ ≫ F.map s.hom
    simp

variable {F W}

/-- If `F` inverts `W`, then every value of the right derived functor of `F` at `X` is isomorphic to
`F(X)`. -/
noncomputable def IsRightDerivedValueAt.isoObjOfInverts (hW : W.IsInvertedBy F) {X : D}
    {c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F)}
    (hc : F.IsRightDerivedValueAt W X c) : c.pt ≅ F.obj X :=
  IsColimit.coconePointUniqueUpToIso hc.isColimit
    (isRightDerivedValueAt_valueCoconeOfInverts F W hW X).isColimit

end CategoryTheory.Functor

end
