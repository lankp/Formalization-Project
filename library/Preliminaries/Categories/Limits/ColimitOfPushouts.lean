/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Limits/ColimitOfPushouts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Colimits of pushout squares along a fixed morphism

Let `a : A ⟶ R` be a morphism and let `D₁, D₂ : J ⥤ C` be diagrams with pushout squares

```
A ---- α j ---> D₁ j
|                |
a               τ j
v                v
R ---- β j ---> D₂ j
```

that are compatible with the transition maps. If `J` is nonempty, then the square of the colimits is
a pushout square.

## Main results

* `CategoryTheory.IsPushout.of_colimit_of_isPushout`: the square of the colimits is a pushout square

## References

* [Stacks Project, Tag 0APJ](https://stacks.math.columbia.edu/tag/0APJ)
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits

/-- Let `J` be nonempty and let `D₁, D₂ : J ⥤ C` be diagrams with pushout squares of
`α j : A ⟶ D₁ j` and `a : A ⟶ R`, with `β j : R ⟶ D₂ j` and `τ j : D₁ j ⟶ D₂ j` compatible with the
transition maps. Then the square of the induced morphisms `u : A ⟶ colim D₁`, `v : R ⟶ colim D₂` and
`w : colim D₁ ⟶ colim D₂` is a pushout square. -/
theorem IsPushout.of_colimit_of_isPushout
    {C : Type u₁} [Category.{v₁} C] {J : Type u₂} [Category.{v₂} J] [Nonempty J]
    {D₁ D₂ : J ⥤ C} {A R : C} (a : A ⟶ R)
    (α : ∀ j, A ⟶ D₁.obj j) (β : ∀ j, R ⟶ D₂.obj j) (τ : ∀ j, D₁.obj j ⟶ D₂.obj j)
    (hβ : ∀ {i j : J} (f : i ⟶ j), β i ≫ D₂.map f = β j)
    (hτ : ∀ {i j : J} (f : i ⟶ j), τ i ≫ D₂.map f = D₁.map f ≫ τ j)
    (hsq : ∀ j, IsPushout (α j) a (τ j) (β j))
    {c₁ : Cocone D₁} (hc₁ : IsColimit c₁) {c₂ : Cocone D₂} (hc₂ : IsColimit c₂)
    {u : A ⟶ c₁.pt} (hu : ∀ j, α j ≫ c₁.ι.app j = u)
    {v : R ⟶ c₂.pt} (hv : ∀ j, β j ≫ c₂.ι.app j = v)
    {w : c₁.pt ⟶ c₂.pt} (hw : ∀ j, c₁.ι.app j ≫ w = τ j ≫ c₂.ι.app j) :
    IsPushout u a w v := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hcomm : u ≫ w = a ≫ v := by
    rw [← hu j₀, ← hv j₀, Category.assoc, hw j₀, (hsq j₀).w_assoc]
  refine IsPushout.of_isColimit' ⟨hcomm⟩ (PushoutCocone.isColimitAux' _ fun S ↦ ?_)
  have hd (j : J) : α j ≫ (c₁.ι.app j ≫ S.inl) = a ≫ S.inr := by
    rw [← Category.assoc, hu j]
    exact S.condition
  let d (j : J) : D₂.obj j ⟶ S.pt := (hsq j).desc _ _ (hd j)
  have hτd (j : J) : τ j ≫ d j = c₁.ι.app j ≫ S.inl := (hsq j).inl_desc _ _ (hd j)
  have hβd (j : J) : β j ≫ d j = S.inr := (hsq j).inr_desc _ _ (hd j)
  have hnat {i j : J} (f : i ⟶ j) : D₂.map f ≫ d j = d i := by
    refine (hsq i).hom_ext ?_ ?_
    · rw [← Category.assoc, hτ f, Category.assoc, hτd j, hτd i, ← Category.assoc, c₁.w f]
    · rw [← Category.assoc, hβ f, hβd j, hβd i]
  let m : c₂.pt ⟶ S.pt :=
    hc₂.desc { pt := S.pt, ι := { app := d, naturality := fun _ _ f ↦ by simpa using hnat f } }
  have hm (j : J) : c₂.ι.app j ≫ m = d j := hc₂.fac _ j
  have hwm : w ≫ m = S.inl := by
    refine hc₁.hom_ext fun j ↦ ?_
    rw [← Category.assoc, hw j, Category.assoc, hm j, hτd j]
  have hvm : v ≫ m = S.inr := by
    rw [← hv j₀, Category.assoc, hm j₀, hβd j₀]
  have huniq (m' : c₂.pt ⟶ S.pt) (h₁ : w ≫ m' = S.inl) (h₂ : v ≫ m' = S.inr) : m' = m := by
    refine hc₂.hom_ext fun j ↦ ?_
    rw [hm j]
    refine (hsq j).hom_ext ?_ ?_
    · rw [← Category.assoc, ← hw j, Category.assoc, h₁, hτd j]
    · rw [← Category.assoc, hv j, h₂, hβd j]
  exact ⟨m, hwm, hvm, fun h₁ h₂ ↦ huniq _ h₁ h₂⟩

end CategoryTheory

end
