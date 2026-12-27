/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Objects whose endomorphisms are the scalars

Let `C` be a linear category over a field `k` and `E` an object with `dim End(E) = 1`.  Every
endomorphism of `E` is a multiple of the identity, and every nonzero one is an isomorphism.

## Main results

* `CategoryTheory.Linear.exists_smul_id_eq_of_finrank_eq_one`: the endomorphisms of `E` are the
  multiples of the identity.
* `CategoryTheory.Linear.isIso_of_finrank_eq_one`: the nonzero ones are isomorphisms.
* `CategoryTheory.Functor.map_smul_id_comp_eq_smul`: for a linear functor `F`, composition with
  `F (c • 𝟙 E)` is multiplication by `c`.
-/

public section

universe w v u

open CategoryTheory.Limits

namespace CategoryTheory

namespace Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- If `End(E)` has dimension one, every endomorphism of `E` is a multiple of the identity. -/
theorem exists_smul_id_eq_of_finrank_eq_one {E : C} (hE : Module.finrank k (E ⟶ E) = 1)
    (t : E ⟶ E) : ∃ c : k, c • 𝟙 E = t := by
  refine (finrank_eq_one_iff_of_nonzero' _ fun h ↦ ?_).1 hE t
  have : Subsingleton (E ⟶ E) := ⟨fun f g ↦ by
    rw [← Category.comp_id f, ← Category.comp_id g, h, comp_zero, comp_zero]⟩
  rw [Module.finrank_zero_of_subsingleton] at hE
  exact zero_ne_one hE

/-- If `End(E)` has dimension one, every nonzero endomorphism of `E` is an isomorphism. -/
theorem isIso_of_finrank_eq_one {E : C} (hE : Module.finrank k (E ⟶ E) = 1) {t : E ⟶ E}
    (ht : t ≠ 0) : IsIso t := by
  obtain ⟨c, rfl⟩ := exists_smul_id_eq_of_finrank_eq_one k hE t
  have hc : c ≠ 0 := fun h ↦ ht (by rw [h, zero_smul])
  exact ⟨c⁻¹ • 𝟙 E, by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_inv_cancel₀ hc,
      one_smul], by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, inv_mul_cancel₀ hc,
      one_smul]⟩

end Linear

/-- For a linear functor `F`, composition with `F (c • 𝟙)` is multiplication by `c`. -/
theorem Functor.map_smul_id_comp_eq_smul {k : Type*} [Semiring k] {C D : Type*} [Category* C]
    [Category* D] [Preadditive C] [Preadditive D] [CategoryTheory.Linear k C]
    [CategoryTheory.Linear k D] (F : C ⥤ D) [F.Linear k] {E : C} {Y : D} (c : k)
    (a : F.obj E ⟶ Y) : F.map (c • 𝟙 E) ≫ a = c • a := by
  rw [F.map_smul, F.map_id, Linear.smul_comp, Category.id_comp]

end CategoryTheory
