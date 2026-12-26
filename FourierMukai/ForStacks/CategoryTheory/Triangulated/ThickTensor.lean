/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.CategoryTheory.Triangulated.Generators
public import FourierMukai.ForStacks.CategoryTheory.Triangulated.UnitMorphismNilpotence
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Objects finitely built from an object and tensor nilpotence

Let `C` be a triangulated category with a tensor product that is triangulated in each variable.
The objects finitely built from `G` are stable under the tensor product with objects finitely built
from the unit.  Hence an object `K` that is killed by a tensor power of the fibre `h : M ⟶ 𝟙` of a
morphism `𝟙 ⟶ G ⊗ G'` is finitely built from `G`.

## Main results

* `CategoryTheory.ObjectProperty.triangEnvelope_tensorObj`: stability under the tensor product.
* `CategoryTheory.ObjectProperty.triangEnvelope_of_whiskerLeft_unitPowMap_eq_zero`: objects killed
  by a tensor power.

## References

* [Nee92] A. Neeman, *The chromatic tower for D(R)*, Lemma 1.2.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated MonoidalCategory

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [MonoidalCategory C]
  [∀ Z : C, (tensorLeft Z).CommShift ℤ] [∀ Z : C, (tensorLeft Z).IsTriangulated]

/-- If `N` is finitely built from `G` and `M` is finitely built from the unit, then `N ⊗ M` is
finitely built from `G`. -/
theorem triangEnvelope_tensorObj {G N M : C} (hN : (singleton G).triangEnvelope N)
    (hM : (singleton (𝟙_ C)).triangEnvelope M) : (singleton G).triangEnvelope (N ⊗ M) := by
  have : (singleton G).Nonempty := nonempty_of_prop ((singleton_iff _ _).2 rfl)
  have := isStableUnderRetracts_inverseImage (singleton G).triangEnvelope (tensorLeft N)
  have h : (singleton (𝟙_ C)).triangEnvelope ≤
      (singleton G).triangEnvelope.inverseImage (tensorLeft N) := by
    rw [triangEnvelope_le_iff]
    rintro _ ⟨⟩
    exact (singleton G).triangEnvelope.prop_of_iso (ρ_ N).symm hN
  exact h M hM

/-- **An object killed by a tensor power is finitely built from `G`** ([Nee92], the proof of
Lemma 1.2).  Let `M ⟶ 𝟙 ⟶ G ⊗ G' ⟶` be a distinguished triangle with first morphism `h`, where `M`,
`G'` and `K` are finitely built from the unit.  If `K ⊗ h^{⊗ n} = 0`, then `K` is finitely built
from `G`. -/
theorem triangEnvelope_of_whiskerLeft_unitPowMap_eq_zero [BraidedCategory C]
    [∀ Z : C, (tensorRight Z).CommShift ℤ] [∀ Z : C, (tensorRight Z).IsTriangulated]
    {G G' K M : C} {h : M ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ G ⊗ G'} {δ : G ⊗ G' ⟶ M⟦(1 : ℤ)⟧}
    (hT : Triangle.mk h c δ ∈ distTriang C) (hG' : (singleton (𝟙_ C)).triangEnvelope G')
    (hM : (singleton (𝟙_ C)).triangEnvelope M) (hK : (singleton (𝟙_ C)).triangEnvelope K) (n : ℕ)
    (h0 : K ◁ unitPowMap h n = 0) : (singleton G).triangEnvelope K := by
  have hG : (singleton G).triangEnvelope G :=
    le_triangEnvelope _ _ ((singleton_iff _ _).2 rfl)
  have : (singleton G).Nonempty := nonempty_of_prop ((singleton_iff _ _).2 rfl)
  have h₁ : unitPowMap h n ▷ K = 0 := by
    rw [← cancel_mono (β_ _ _).hom, BraidedCategory.braiding_naturality_left, h0, comp_zero,
      zero_comp]
  have h₂ : tensorPowMap h n ▷ K = 0 := by
    have : tensorPowMap h n = unitPowMap h n ≫ (tensorPowUnitIso n).inv := by
      rw [unitPowMap, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [this, comp_whiskerRight, h₁, zero_comp]
  exact prop_of_tensorPowMap_whiskerRight_eq_zero _
    (trW.mk _ hT (triangEnvelope_tensorObj hG hG')) (fun N hN ↦ triangEnvelope_tensorObj hN hM) K
    (fun N hN ↦ triangEnvelope_tensorObj hN hK) n h₂

end CategoryTheory.ObjectProperty
