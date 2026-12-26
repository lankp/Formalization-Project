/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Morphisms out of the image of a biproduct under an additive functor

For an additive functor `F` the image `F(A₁ ⊞ A₂)` is a biproduct of `F(A₁)` and `F(A₂)`, so that
the morphisms out of it are the pairs of morphisms out of `F(A₁)` and `F(A₂)`.

## Main definitions

* `CategoryTheory.Functor.biprodDesc`: the morphism `(l₁, l₂)` out of `F(A₁ ⊞ A₂)`.

## Main results

* `CategoryTheory.Functor.eq_biprodDesc`: every morphism out of `F(A₁ ⊞ A₂)` is of this form.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {A₁ A₂ : C} [HasBinaryBiproduct A₁ A₂]

/-- The morphism `(l₁, l₂)` out of `F(A₁ ⊞ A₂)`, for a functor `F` and morphisms `l₁` and `l₂` out
of `F(A₁)` and `F(A₂)`. -/
def biprodDesc (F : C ⥤ D) {U : D} (l₁ : F.obj A₁ ⟶ U) (l₂ : F.obj A₂ ⟶ U) :
    F.obj (A₁ ⊞ A₂) ⟶ U :=
  F.map biprod.fst ≫ l₁ + F.map biprod.snd ≫ l₂

variable (F : C ⥤ D) [F.Additive] {U : D}

/-- The restriction of `(l₁, l₂)` to `F(A₁)` is `l₁`. -/
@[reassoc (attr := simp)]
theorem map_inl_comp_biprodDesc (l₁ : F.obj A₁ ⟶ U) (l₂ : F.obj A₂ ⟶ U) :
    F.map biprod.inl ≫ F.biprodDesc l₁ l₂ = l₁ := by
  simp [biprodDesc, ← Functor.map_comp_assoc]

/-- The restriction of `(l₁, l₂)` to `F(A₂)` is `l₂`. -/
@[reassoc (attr := simp)]
theorem map_inr_comp_biprodDesc (l₁ : F.obj A₁ ⟶ U) (l₂ : F.obj A₂ ⟶ U) :
    F.map biprod.inr ≫ F.biprodDesc l₁ l₂ = l₂ := by
  simp [biprodDesc, ← Functor.map_comp_assoc]

/-- A morphism out of `F(A₁ ⊞ A₂)` is determined by its restrictions to `F(A₁)` and `F(A₂)`. -/
theorem eq_biprodDesc (p : F.obj (A₁ ⊞ A₂) ⟶ U) :
    p = F.biprodDesc (F.map biprod.inl ≫ p) (F.map biprod.inr ≫ p) := by
  rw [biprodDesc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Preadditive.add_comp,
    ← Functor.map_add, biprod.total, Functor.map_id, Category.id_comp]

/-- A morphism out of `F(A₁ ⊞ A₂)` with restrictions `l₁` and `l₂` is `(l₁, l₂)`. -/
theorem eq_biprodDesc_of {p : F.obj (A₁ ⊞ A₂) ⟶ U} {l₁ : F.obj A₁ ⟶ U} {l₂ : F.obj A₂ ⟶ U}
    (h₁ : F.map biprod.inl ≫ p = l₁) (h₂ : F.map biprod.inr ≫ p = l₂) :
    p = F.biprodDesc l₁ l₂ := by
  rw [eq_biprodDesc F p, h₁, h₂]

omit [F.Additive] in
/-- `(l₁, l₂)` followed by `k` is `(l₁ ≫ k, l₂ ≫ k)`. -/
theorem biprodDesc_comp (l₁ : F.obj A₁ ⟶ U) (l₂ : F.obj A₂ ⟶ U) {V : D} (k : U ⟶ V) :
    F.biprodDesc l₁ l₂ ≫ k = F.biprodDesc (l₁ ≫ k) (l₂ ≫ k) := by
  simp [biprodDesc]

end CategoryTheory.Functor
