/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/InternalHomUnitHomothety.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Preliminaries.Categories.Monoidal.InternalHomEvaluationBijection

/-!
# Internal Homs that are isomorphic to the unit object

Let `c : A ⊗ K ⟶ K` exhibit `A` as an internal Hom from `K` to `K` in a monoidal category `C`, and
let `a : 𝟙_ C ⟶ A` satisfy `a ▷ K ≫ c = (λ_ K).hom`. If `A` is isomorphic to `𝟙_ C`, then `a` is an
isomorphism. The object `A` has a multiplication, the composition, for which `a` is a left unit.

## Main definitions

* `CategoryTheory.MonoidalCategory.internalHomMul`: the composition `A ⊗ A ⟶ A`

## Main results

* `CategoryTheory.MonoidalCategory.isIso_unit_of_iso_tensorUnit`: a left unit of a multiplication on
  an object that is isomorphic to `𝟙_ C` is an isomorphism
* `CategoryTheory.MonoidalCategory.isIso_of_whiskerRight_comp_eq_leftUnitor_of_iso_tensorUnit`: `a`
  is an isomorphism -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Endomorphisms of the unit object -/

/-- The endomorphisms of the unit object commute. -/
theorem comp_comm_tensorUnit (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f := by
  have hl := leftUnitor_inv_naturality g
  have hr : f ≫ (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv ≫ f ▷ 𝟙_ C := by
    rw [unitors_inv_equal]
    exact rightUnitor_inv_naturality f
  rw [← cancel_mono (λ_ (𝟙_ C)).inv, Category.assoc, Category.assoc, hl, reassoc_of% hr,
    ← whisker_exchange, ← reassoc_of% hl, ← hr]

/-! ### A left unit on an object isomorphic to the unit object -/

/-- Let `a : 𝟙_ C ⟶ A` and `m : A ⊗ A ⟶ A` satisfy `a ▷ A ≫ m = (λ_ A).hom`. If `A` is isomorphic to
`𝟙_ C`, then `a` is an isomorphism. -/
theorem isIso_unit_of_iso_tensorUnit {A : C} (a : 𝟙_ C ⟶ A) (m : A ⊗ A ⟶ A)
    (ha : a ▷ A ≫ m = (λ_ A).hom) (ψ : A ≅ 𝟙_ C) : IsIso a := by
  have h₁ := leftUnitor_inv_naturality ψ.inv
  have h₂ : a ≫ (ρ_ A).inv = (λ_ (𝟙_ C)).inv ≫ (a ▷ 𝟙_ C) := by
    rw [unitors_inv_equal]
    exact rightUnitor_inv_naturality a
  have hsplit : a ≫ ((ρ_ A).inv ≫ (A ◁ ψ.inv) ≫ m ≫ ψ.hom) = 𝟙 (𝟙_ C) := by
    rw [reassoc_of% h₂, ← reassoc_of% whisker_exchange a ψ.inv, ← reassoc_of% h₁,
      reassoc_of% ha, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  have hiso : IsIso (a ≫ ψ.hom) := by
    refine ⟨ψ.inv ≫ (ρ_ A).inv ≫ (A ◁ ψ.inv) ≫ m ≫ ψ.hom, ?_, ?_⟩
    · rw [Category.assoc, Iso.hom_inv_id_assoc]
      exact hsplit
    · rw [← comp_comm_tensorUnit, Category.assoc, Iso.hom_inv_id_assoc]
      exact hsplit
  exact IsIso.of_isIso_comp_right a ψ.hom

/-! ### The composition on an internal hom from `K` to `K` -/

/-- The composition on an internal hom `A` from `K` to `K`: the morphism `A ⊗ A ⟶ A` matched by
the bijections of `c` with evaluating twice. -/
def internalHomMul {K A : C} (c : A ⊗ K ⟶ K)
    (hc : ∀ Z : C, Function.Bijective fun x : Z ⟶ A ↦ x ▷ K ≫ c) : A ⊗ A ⟶ A :=
  Function.surjInv (hc (A ⊗ A)).surjective ((α_ A A K).hom ≫ (A ◁ c) ≫ c)

/-- The evaluation of a composite is the iterated evaluation. -/
theorem whiskerRight_internalHomMul_comp {K A : C} (c : A ⊗ K ⟶ K)
    (hc : ∀ Z : C, Function.Bijective fun x : Z ⟶ A ↦ x ▷ K ≫ c) :
    internalHomMul c hc ▷ K ≫ c = (α_ A A K).hom ≫ (A ◁ c) ≫ c :=
  Function.surjInv_eq (hc (A ⊗ A)).surjective _

/-- If `a : 𝟙_ C ⟶ A` satisfies `a ▷ K ≫ c = (λ_ K).hom`, then it is a left unit for the
composition. -/
theorem whiskerRight_comp_internalHomMul {K A : C} (c : A ⊗ K ⟶ K)
    (hc : ∀ Z : C, Function.Bijective fun x : Z ⟶ A ↦ x ▷ K ≫ c)
    {a : 𝟙_ C ⟶ A} (ha : a ▷ K ≫ c = (λ_ K).hom) :
    a ▷ A ≫ internalHomMul c hc = (λ_ A).hom := by
  refine (hc (𝟙_ C ⊗ A)).injective ?_
  show (a ▷ A ≫ internalHomMul c hc) ▷ K ≫ c = (λ_ A).hom ▷ K ≫ c
  rw [comp_whiskerRight, Category.assoc, whiskerRight_internalHomMul_comp,
    associator_naturality_left_assoc, ← reassoc_of% whisker_exchange a c, ha,
    leftUnitor_naturality, leftUnitor_tensor_hom_assoc, Iso.hom_inv_id_assoc]

/-! ### The result -/

/-- Let `c : A ⊗ K ⟶ K` exhibit `A` as an internal Hom from `K` to `K` and let `a : 𝟙_ C ⟶ A`
satisfy `a ▷ K ≫ c = (λ_ K).hom`. If `A` is isomorphic to `𝟙_ C`, then `a` is an isomorphism. -/
theorem isIso_of_whiskerRight_comp_eq_leftUnitor_of_iso_tensorUnit {K A : C} (c : A ⊗ K ⟶ K)
    (hc : ∀ Z : C, Function.Bijective fun x : Z ⟶ A ↦ x ▷ K ≫ c)
    {a : 𝟙_ C ⟶ A} (ha : a ▷ K ≫ c = (λ_ K).hom) (ψ : A ≅ 𝟙_ C) : IsIso a :=
  isIso_unit_of_iso_tensorUnit a (internalHomMul c hc)
    (whiskerRight_comp_internalHomMul c hc ha) ψ

end CategoryTheory.MonoidalCategory

end
