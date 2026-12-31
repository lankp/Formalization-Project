/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerCoherenceUnique.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerIntegerCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCommutativity

/-!
# The multiplication of tensor powers is unique

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v u w

namespace DCAG.SheafOfModules.TensorPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

section Cancel

variable {D : Type u} [Category.{v} D] {A B E : D}

/-- An isomorphism on the left may be cancelled. -/
theorem iso_cancel_left (a : A ≅ B) {u v : B ≅ E} (h : a ≪≫ u = a ≪≫ v) : u = v :=
  Iso.ext ((cancel_epi a.hom).mp (congrArg Iso.hom h))

/-- An isomorphism on the right may be cancelled. -/
theorem iso_cancel_right (r : B ≅ E) {u v : A ≅ B} (h : u ≪≫ r = v ≪≫ r) : u = v :=
  Iso.ext ((cancel_mono r.hom).mp (congrArg Iso.hom h))

end Cancel

/-- The isomorphism `i ⊗ N` is the image of `i` under `- ⊗ N`. -/
theorem tensorSheafMapIso_refl_right_eq_map
    {M M' : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)} (i : M ≅ M')
    (N : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    tensorSheafMapIso O hO i (Iso.refl N) =
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
          N).mapIso i := by
  apply Iso.ext
  simp only [tensorSheafMapIso]
  congr 1

/-- If `- ⊗ N` is an equivalence and `i ⊗ N = j ⊗ N`, then `i = j`. -/
theorem iso_eq_of_tensorSheafMapIso_refl_right
    {M M' N : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)}
    [((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        N).IsEquivalence]
    {i i' : M ≅ M'}
    (h : tensorSheafMapIso O hO i (Iso.refl N) = tensorSheafMapIso O hO i' (Iso.refl N)) :
    i = i' := by
  rw [tensorSheafMapIso_refl_right_eq_map, tensorSheafMapIso_refl_right_eq_map] at h
  exact Iso.ext (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        N).map_injective
    (congrArg Iso.hom h))

namespace TensorPowerCoherence

variable (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
  [IsInvertible O hO L] (c c' : TensorPowerCoherence O hO L)

/-- Two coherent multiplications agree for `(n, 0)`. -/
theorem mulIso_zero_right_eq (n : ℤ) : c.mulIso n 0 = c'.mulIso n 0 :=
  iso_cancel_right _ ((c.mul_zero_right n).trans (c'.mul_zero_right n).symm)

/-- Two coherent multiplications agree for `(n, 1)`. -/
theorem mulIso_one_right_eq (n : ℤ) : c.mulIso n 1 = c'.mulIso n 1 :=
  (c.mul_one_right n).trans (c'.mul_one_right n).symm

/-- If two coherent multiplications agree for all `(k, m)`, then so for all `(n, m + 1)`. -/
theorem mulIso_succ_right_eq (m : ℤ) (ih : ∀ k : ℤ, c.mulIso k m = c'.mulIso k m) (n : ℤ) :
    c.mulIso n (m + 1) = c'.mulIso n (m + 1) := by
  have h := c.mul_assoc n m 1
  rw [ih n, mulIso_one_right_eq O hO L c c' (n + m), mulIso_one_right_eq O hO L c c' m] at h
  exact iso_cancel_right _ (iso_cancel_left _ (iso_cancel_left _ (h.symm.trans
    (c'.mul_assoc n m 1))))

/-- If two coherent multiplications agree for all `(k, m + 1)`, then so for all `(n, m)`. -/
theorem mulIso_pred_right_eq (m : ℤ) (ih : ∀ k : ℤ, c.mulIso k (m + 1) = c'.mulIso k (m + 1))
    (n : ℤ) : c.mulIso n m = c'.mulIso n m := by
  have := isInvertible_tensorPower O hO L 1
  have h := c.mul_assoc n m 1
  rw [ih n, mulIso_one_right_eq O hO L c c' m] at h
  have key := h.trans (c'.mul_assoc n m 1).symm
  rw [mulIso_one_right_eq O hO L c c' (n + m)] at key
  exact iso_eq_of_tensorSheafMapIso_refl_right O hO (iso_cancel_right _ key)

/-- Two coherent multiplications of tensor powers agree. -/
theorem mulIso_eq (n m : ℤ) : c.mulIso n m = c'.mulIso n m := by
  suffices h : ∀ m : ℤ, ∀ n : ℤ, c.mulIso n m = c'.mulIso n m from h m n
  intro m
  induction m using Int.induction_on with
  | zero => exact mulIso_zero_right_eq O hO L c c'
  | succ k ih => exact mulIso_succ_right_eq O hO L c c' (k : ℤ) ih
  | pred k ih =>
      refine mulIso_pred_right_eq O hO L c c' (-(k : ℤ) - 1) ?_
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) from by ring]
      exact ih

end TensorPowerCoherence

/-- Each coherent multiplication of tensor powers is `coherentMulIso`. -/
theorem coherentMulIso_eq
    (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) [IsInvertible O hO L]
    (c : TensorPowerCoherence O hO L) (n m : ℤ) : c.mulIso n m = coherentMulIso O hO L n m :=
  TensorPowerCoherence.mulIso_eq O hO L c (tensorPowerCoherence O hO L) n m

end DCAG.SheafOfModules.TensorPower
