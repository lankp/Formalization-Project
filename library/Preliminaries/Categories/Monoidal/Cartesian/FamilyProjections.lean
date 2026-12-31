/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Preliminaries.Categories.Monoidal.Cartesian.Translation

/-!
# Projections and an action on a product of four objects

Let $G$, $X_1$ and $X_2$ be objects of a cartesian monoidal category. This file treats the
projections of $(G \times X_2) \times (X_1 \times X_2)$ and the cartesian squares in which they
occur. If $G$ acts on $X_1$, it acts on $X_1 \times X_2$ through the first factor.

## Main definitions

* `CategoryTheory.CartesianMonoidalCategory.familyFst`,
  `CategoryTheory.CartesianMonoidalCategory.familySnd`,
  `CategoryTheory.CartesianMonoidalCategory.familyProj`: the projections.
* `CategoryTheory.CartesianMonoidalCategory.familyFibre`: the inclusion given by points of $G$ and
  $X_2$.
* `CategoryTheory.CartesianMonoidalCategory.familyAct`: the action on $X_1 \times X_2$.

## Tags

cartesian monoidal category, action, fibre product
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u v

namespace CategoryTheory.CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (G X₁ X₂ : C)

/-- The morphism $(g, y', x, y) \mapsto (x, y')$ from $(G \times X_2) \times (X_1 \times X_2)$ to
$X_1 \times X_2$. -/
def familyFst : (G ⊗ X₂) ⊗ (X₁ ⊗ X₂) ⟶ X₁ ⊗ X₂ :=
  lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _)

/-- The morphism $(g, y', x, y) \mapsto (g, x, y)$ from $(G \times X_2) \times (X_1 \times X_2)$ to
$G \times (X_1 \times X_2)$. -/
def familySnd : (G ⊗ X₂) ⊗ (X₁ ⊗ X₂) ⟶ G ⊗ (X₁ ⊗ X₂) :=
  lift (fst _ _ ≫ fst _ _) (snd _ _)

/-- The morphism $(g, y', x, y) \mapsto (g, y', y)$ from $(G \times X_2) \times (X_1 \times X_2)$ to
$(G \times X_2) \times X_2$. -/
def familyProj : (G ⊗ X₂) ⊗ (X₁ ⊗ X₂) ⟶ (G ⊗ X₂) ⊗ X₂ :=
  lift (fst _ _) (snd _ _ ≫ snd _ _)

/-- $(G \times X_2) \times (X_1 \times X_2)$ is the product of $X_1 \times X_2$ and
$G \times (X_1 \times X_2)$ over $X_1$. -/
theorem isPullback_familyFst :
    IsPullback (familyFst G X₁ X₂) (familySnd G X₁ X₂) (fst X₁ X₂)
      (snd G (X₁ ⊗ X₂) ≫ fst _ _) := by
  refine ⟨⟨by simp [familyFst, familySnd]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ lift (lift (s.snd ≫ fst _ _) (s.fst ≫ snd _ _)) (s.snd ≫ snd _ _)) ?_ ?_ ?_⟩⟩
  · intro s
    have := s.condition
    apply hom_ext <;> simp_all [familyFst]
  · intro s
    apply hom_ext <;> simp [familySnd]
  · intro s m h₁ h₂
    rw [← h₁, ← h₂]
    apply hom_ext
    · apply hom_ext <;> simp [familyFst, familySnd]
    · simp [familySnd]

/-- $G \times (X_1 \times X_2)$ is the product of $X_1$ and $G \times X_2$. -/
theorem isPullback_familyBase :
    IsPullback (snd G (X₁ ⊗ X₂) ≫ fst _ _) (lift (fst _ _) (snd G (X₁ ⊗ X₂) ≫ snd _ _))
      (toUnit X₁) (toUnit (G ⊗ X₂)) := by
  refine ⟨⟨toUnit_unique _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ lift (s.snd ≫ fst _ _) (lift s.fst (s.snd ≫ snd _ _))) ?_ ?_ ?_⟩⟩
  · intro s
    simp
  · intro s
    apply hom_ext <;> simp
  · intro s m h₁ h₂
    rw [← h₁, ← h₂]
    apply hom_ext
    · simp
    · apply hom_ext <;> simp

/-- $(G \times X_2) \times (X_1 \times X_2)$ is the product of $(G \times X_2) \times X_2$ and
$X_1$. -/
theorem isPullback_familyProj :
    IsPullback (familyProj G X₁ X₂) (snd _ _ ≫ fst X₁ X₂) (toUnit _) (toUnit _) := by
  refine ⟨⟨toUnit_unique _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ lift (s.fst ≫ fst _ _) (lift s.snd (s.fst ≫ snd _ _))) ?_ ?_ ?_⟩⟩
  · intro s
    apply hom_ext <;> simp [familyProj]
  · intro s
    simp
  · intro s m h₁ h₂
    rw [← h₁, ← h₂]
    apply hom_ext
    · simp [familyProj]
    · apply hom_ext <;> simp [familyProj]

/-- The product is the fibre product over the terminal object. -/
theorem isPullback_snd_fst_toUnit :
    IsPullback (snd X₁ X₂) (fst X₁ X₂) (toUnit _) (toUnit _) := by
  refine ⟨⟨toUnit_unique _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ lift s.snd s.fst) ?_ ?_ ?_⟩⟩
  · simp
  · simp
  · intro s m h₁ h₂
    rw [← h₁, ← h₂]
    apply hom_ext <;> simp

variable {G X₁ X₂} (l : 𝟙_ C ⟶ G) (y : 𝟙_ C ⟶ X₂)

/-- The inclusion $(x, y) \mapsto (\lambda, y', x, y)$ of $X_1 \times X_2$ for points $\lambda$ of
$G$ and $y'$ of $X_2$. -/
def familyFibre : X₁ ⊗ X₂ ⟶ (G ⊗ X₂) ⊗ (X₁ ⊗ X₂) := lift (toUnit _ ≫ lift l y) (𝟙 _)

/-- The square of the inclusions $(x, y) \mapsto (\lambda, y', x, y)$ and
$y \mapsto (\lambda, y', y)$ is cartesian. -/
theorem isPullback_familyFibre : IsPullback (familyFibre (X₁ := X₁) l y) (snd X₁ X₂)
    (familyProj G X₁ X₂) (lift (toUnit _ ≫ lift l y) (𝟙 X₂)) := by
  refine IsPullback.of_right ?_ ?_ (isPullback_familyProj G X₁ X₂).flip
  · rw [toUnit_unique (lift (toUnit X₂ ≫ lift l y) (𝟙 X₂) ≫ toUnit _) (toUnit _)]
    have : familyFibre (X₁ := X₁) l y ≫ snd _ _ ≫ fst X₁ X₂ = fst _ _ := by simp [familyFibre]
    rw [this]
    exact (isPullback_snd_fst_toUnit X₁ X₂).flip
  · apply hom_ext <;> simp [familyFibre, familyProj]

theorem familyFibre_familyFst : familyFibre (X₁ := X₁) l y ≫ familyFst G X₁ X₂ =
    fst _ _ ≫ lift (𝟙 _) (toUnit _ ≫ y) := by
  apply hom_ext <;> simp [familyFibre, familyFst]

section Action

/-- The action $(g, x, y) \mapsto (gx, y)$ of $G$ on $X_1 \times X_2$ through the first factor. -/
def familyAct (G X₁ X₂ : C) [MonObj G] [ModObj G X₁] : G ⊗ (X₁ ⊗ X₂) ⟶ X₁ ⊗ X₂ :=
  lift (fst G (X₁ ⊗ X₂) • (snd G (X₁ ⊗ X₂) ≫ fst X₁ X₂)) (snd _ _ ≫ snd _ _)

theorem familyFibre_familySnd_familyAct [MonObj G] [ModObj G X₁] :
    familyFibre (X₁ := X₁) l y ≫ familySnd G X₁ X₂ ≫ familyAct G X₁ X₂ =
      ModObj.translate X₁ l ▷ X₂ := by
  apply hom_ext
  · simp only [familyAct, Category.assoc, lift_fst, whiskerRight_fst, ModObj.comp_translate,
      ModObj.comp_smul]
    congr 1 <;> simp [familyFibre, familySnd]
  · simp [familyFibre, familySnd, familyAct]

/-- The automorphism $(g, x, y) \mapsto (g, gx, y)$ of $G \times (X_1 \times X_2)$. -/
def familyShear (G X₁ X₂ : C) [GrpObj G] [ModObj G X₁] : G ⊗ (X₁ ⊗ X₂) ≅ G ⊗ (X₁ ⊗ X₂) where
  hom := lift (fst _ _) (familyAct G X₁ X₂)
  inv := lift (fst _ _)
    (lift ((fst G (X₁ ⊗ X₂))⁻¹ • (snd G (X₁ ⊗ X₂) ≫ fst X₁ X₂)) (snd _ _ ≫ snd _ _))
  hom_inv_id := by
    apply hom_ext
    · simp
    · apply hom_ext
      · simp [familyAct, ModObj.comp_smul, GrpObj.comp_inv, smul_smul]
      · simp [familyAct]
  inv_hom_id := by
    apply hom_ext
    · simp
    · apply hom_ext
      · simp [familyAct, ModObj.comp_smul, smul_smul]
      · simp [familyAct]

@[reassoc]
theorem familyShear_hom_snd [GrpObj G] [ModObj G X₁] :
    (familyShear G X₁ X₂).hom ≫ snd _ _ = familyAct G X₁ X₂ := by simp [familyShear]

end Action

end CategoryTheory.CartesianMonoidalCategory
