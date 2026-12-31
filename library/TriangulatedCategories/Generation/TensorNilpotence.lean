/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# Tensor powers of a morphism and thick subcategories

Let `C` be a triangulated category with a monoidal structure whose tensor product is triangulated
in each variable, and let `P` be a triangulated subcategory of `C`.  If the cone of `f : X ⟶ Y`
lies in `P`, and `P` is closed under `- ⊗ X` and `Y ⊗ -`, then the cone of every tensor power
`f^{⊗ n} : X^{⊗ n} ⟶ Y^{⊗ n}` lies in `P`.  Suppose moreover that `Y` is the unit, that `P` is
closed under `- ⊗ Z` and under direct summands, and that `f^{⊗ n} ⊗ Z = 0`.  Then `Z` is a direct
summand of `cone(f^{⊗ n}) ⊗ Z`, so it lies in `P`.

## Main definitions

* `CategoryTheory.MonoidalCategory.tensorPowMap`: the tensor power `f^{⊗ n}` of a morphism, on
  AxiomMath's `tensorPow`.

## Main results

* `CategoryTheory.ObjectProperty.trW_tensorPowMap`: the cones of the tensor powers of `f` lie in
  `P`.
* `CategoryTheory.ObjectProperty.prop_of_tensorPowMap_whiskerRight_eq_zero`: `Z` lies in `P` if
  `f^{⊗ n} ⊗ Z = 0`.

## References

* [Nee92] A. Neeman, *The chromatic tower for D(R)*, Lemma 1.2.
-/

@[expose] public section

namespace CategoryTheory

open Limits Pretriangulated MonoidalCategory

namespace MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The tensor power `f^{⊗ n} : X^{⊗ n} ⟶ Y^{⊗ n}` of a morphism `f : X ⟶ Y`. -/
def tensorPowMap {X Y : C} (f : X ⟶ Y) : ∀ n : ℕ, tensorPow X n ⟶ tensorPow Y n
  | 0 => 𝟙 _
  | n + 1 => tensorPowMap f n ⊗ₘ f

/-- The tensor power $f^{\otimes 0}$ is the identity. -/
@[simp]
theorem tensorPowMap_zero {X Y : C} (f : X ⟶ Y) : tensorPowMap f 0 = 𝟙 _ :=
  rfl

/-- The tensor power $f^{\otimes (n+1)}$ of `f : X ⟶ Y` is $f^{\otimes n} \otimes X$ followed by
$Y^{\otimes n} \otimes f$. -/
theorem tensorPowMap_succ {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    tensorPowMap f (n + 1) = tensorPowMap f n ▷ X ≫ tensorPow Y n ◁ f :=
  tensorHom_def _ _

/-- The tensor powers of the unit are the unit. -/
def tensorPowUnitIso : ∀ n : ℕ, tensorPow (𝟙_ C) n ≅ 𝟙_ C
  | 0 => Iso.refl _
  | n + 1 => ρ_ _ ≪≫ tensorPowUnitIso n

/-- The identification of the tensor power $\mathbb 1^{\otimes 0}$ with the unit is the identity. -/
@[simp]
theorem tensorPowUnitIso_zero : tensorPowUnitIso (C := C) 0 = Iso.refl _ :=
  rfl

end MonoidalCategory

namespace ObjectProperty

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  (P : ObjectProperty C)

/-- If the cone of `f` lies in `P` and `P` is closed under `- ⊗ Z`, then the cone of `f ⊗ Z` lies
in `P`. -/
theorem trW_whiskerRight {X Y : C} {f : X ⟶ Y} (hf : P.trW f) (Z : C)
    [(tensorRight Z).CommShift ℤ] [(tensorRight Z).IsTriangulated]
    (hP : ∀ N, P N → P (N ⊗ Z)) : P.trW (f ▷ Z) := by
  obtain ⟨N, g, h, hT, hN⟩ := (P.trW_iff f).1 hf
  exact trW.mk P ((tensorRight Z).map_distinguished _ hT) (hP N hN)

/-- If the cone of `f` lies in `P` and `P` is closed under `Z ⊗ -`, then the cone of `Z ⊗ f` lies
in `P`. -/
theorem trW_whiskerLeft {X Y : C} {f : X ⟶ Y} (hf : P.trW f) (Z : C)
    [(tensorLeft Z).CommShift ℤ] [(tensorLeft Z).IsTriangulated]
    (hP : ∀ N, P N → P (Z ⊗ N)) : P.trW (Z ◁ f) := by
  obtain ⟨N, g, h, hT, hN⟩ := (P.trW_iff f).1 hf
  exact trW.mk P ((tensorLeft Z).map_distinguished _ hT) (hP N hN)

omit [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- A property closed under `Y ⊗ -` is closed under `Y^{⊗ n} ⊗ -`. -/
theorem prop_tensorPow_tensorObj [P.IsClosedUnderIsomorphisms] {Y : C}
    (hP : ∀ N, P N → P (Y ⊗ N)) (n : ℕ) : ∀ N, P N → P (tensorPow Y n ⊗ N) := by
  induction n with
  | zero => exact fun N hN ↦ P.prop_of_iso (λ_ N).symm hN
  | succ n ih => exact fun N hN ↦ P.prop_of_iso (α_ _ _ _).symm (ih _ (hP N hN))

/-- **The cones of the tensor powers of a morphism**: if the cone of `f : X ⟶ Y` lies in a
triangulated subcategory `P` closed under `- ⊗ X` and `Y ⊗ -`, then so does the cone of
`f^{⊗ n}`. -/
theorem trW_tensorPowMap [IsTriangulated C] [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [∀ Z : C, (tensorLeft Z).CommShift ℤ] [∀ Z : C, (tensorLeft Z).IsTriangulated]
    {X Y : C} [(tensorRight X).CommShift ℤ] [(tensorRight X).IsTriangulated] {f : X ⟶ Y}
    (hf : P.trW f) (hX : ∀ N, P N → P (N ⊗ X)) (hY : ∀ N, P N → P (Y ⊗ N)) (n : ℕ) :
    P.trW (tensorPowMap f n) := by
  induction n with
  | zero => exact P.trW.id_mem _
  | succ n ih =>
    rw [tensorPowMap_succ]
    exact P.trW.comp_mem _ _ (P.trW_whiskerRight ih X hX)
      (P.trW_whiskerLeft hf _ (P.prop_tensorPow_tensorObj hY n))

/-- If the cone of `f : X ⟶ Y` lies in `P`, which is closed under `- ⊗ Z` and direct summands, and
`f ⊗ Z = 0`, then `Y ⊗ Z` lies in `P`: it is a direct summand of `cone(f) ⊗ Z`. -/
theorem prop_tensorObj_of_whiskerRight_eq_zero [P.IsStableUnderRetracts] {X Y : C} {f : X ⟶ Y}
    (hf : P.trW f) (Z : C) [(tensorRight Z).CommShift ℤ] [(tensorRight Z).IsTriangulated]
    (hP : ∀ N, P N → P (N ⊗ Z)) (h : f ▷ Z = 0) : P (Y ⊗ Z) := by
  obtain ⟨N, g, k, hT, hN⟩ := (P.trW_iff f).1 hf
  have hT' := (tensorRight Z).map_distinguished _ hT
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ hT' (𝟙 (Y ⊗ Z))
    ((Category.comp_id _).trans h)
  exact P.prop_of_retract ⟨g ▷ Z, r, hr.symm⟩ (hP N hN)

/-- **An object killed by a tensor power of a morphism to the unit** ([Nee92], the end of the proof
of Lemma 1.2).  Let `P` be a triangulated subcategory closed under direct summands that contains
the cone of `f : X ⟶ 𝟙` and is closed under `- ⊗ X` and `- ⊗ Z`.  If `f^{⊗ n} ⊗ Z = 0`, then `Z`
lies in `P`. -/
theorem prop_of_tensorPowMap_whiskerRight_eq_zero [IsTriangulated C] [P.IsTriangulated]
    [P.IsStableUnderRetracts] [∀ Z : C, (tensorLeft Z).CommShift ℤ]
    [∀ Z : C, (tensorLeft Z).IsTriangulated] {X : C} [(tensorRight X).CommShift ℤ]
    [(tensorRight X).IsTriangulated] {f : X ⟶ 𝟙_ C} (hf : P.trW f)
    (hX : ∀ N, P N → P (N ⊗ X)) (Z : C) [(tensorRight Z).CommShift ℤ]
    [(tensorRight Z).IsTriangulated] (hZ : ∀ N, P N → P (N ⊗ Z)) (n : ℕ)
    (h : tensorPowMap f n ▷ Z = 0) : P Z :=
  P.prop_of_iso (whiskerRightIso (tensorPowUnitIso n) Z ≪≫ λ_ Z)
    (P.prop_tensorObj_of_whiskerRight_eq_zero
      (P.trW_tensorPowMap hf hX (fun N hN ↦ P.prop_of_iso (λ_ N).symm hN) n) Z hZ h)

end ObjectProperty

end CategoryTheory
