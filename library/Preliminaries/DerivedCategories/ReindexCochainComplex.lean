/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ReindexCochainComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Translation of a cochain complex without signs

## Main definitions

* `CochainComplex.reindexBy`: the complex with the terms `F^{k + n}` and the differentials of `F`,
  without a sign.
* `CochainComplex.reindexByIsoShift`: its isomorphism with the shift `F⟦k⟧`, which is `(-1)^{kn}` in
  degree `n`.

## Main results

* `CochainComplex.reindexByIsoShift_hom_f`, `CochainComplex.reindexByIsoShift_inv_f`: the components
  of the isomorphism.
* `CochainComplex.negOnePow_shift_summand_cancel`: `(-1)^{kq} · (-1)^{pk} = (-1)^{k(p + q)}`.
-/

@[expose] public section

open CategoryTheory

namespace CochainComplex

/-- The complex with the term `F^{k + n}` in degree `n` and the differentials of `F`, without a
sign. An abbreviation, so that its terms unfold to those of `F`. -/
abbrev reindexBy {A : Type*} [Category A] [Limits.HasZeroMorphisms A]
    (F : CochainComplex A ℤ) (k : ℤ) : CochainComplex A ℤ where
  X n := F.X (k + n)
  d n m := F.d (k + n) (k + m)
  shape i j hij := F.shape _ _ (by
    simp only [ComplexShape.up_Rel] at hij ⊢
    lia)
  d_comp_d' i j l _ _ := F.d_comp_d _ _ _

/-- The term of `reindexBy F k` in degree `n` is `F^{k + n}`. -/
@[simp]
lemma reindexBy_X {A : Type*} [Category A] [Limits.HasZeroMorphisms A]
    (F : CochainComplex A ℤ) (k n : ℤ) : (reindexBy F k).X n = F.X (k + n) := rfl

/-- The differentials of `reindexBy F k` are those of `F`. -/
@[simp]
lemma reindexBy_d {A : Type*} [Category A] [Limits.HasZeroMorphisms A]
    (F : CochainComplex A ℤ) (k n m : ℤ) :
    (reindexBy F k).d n m = F.d (k + n) (k + m) := rfl

/-- The isomorphism of `reindexBy F k` with the shift `F⟦k⟧` that is `(-1)^{kn}` in degree `n`. -/
noncomputable def reindexByIsoShift {A : Type*} [Category A] [Preadditive A]
    (F : CochainComplex A ℤ) (k : ℤ) :
    reindexBy F k ≅ (CategoryTheory.shiftFunctor (CochainComplex A ℤ) k).obj F :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      { hom := (k * n).negOnePow • (F.XIsoOfEq (by lia : k + n = n + k)).hom
        inv := (k * n).negOnePow • (F.XIsoOfEq (by lia : k + n = n + k)).inv
        hom_inv_id := by
          rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
            Int.units_mul_self, one_smul, Iso.hom_inv_id]
        inv_hom_id := by
          rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
            Int.units_mul_self, one_smul, Iso.inv_hom_id] })
    (fun i j hij ↦ by
      obtain rfl : j = i + 1 := by
        simp only [ComplexShape.up_Rel] at hij
        lia
      simp only [CochainComplex.shiftFunctor_obj_d', Linear.units_smul_comp,
        Linear.comp_units_smul, smul_smul, HomologicalComplex.XIsoOfEq_hom_comp_d,
        HomologicalComplex.d_comp_XIsoOfEq_hom]
      congr 1
      rw [mul_add, mul_one, Int.negOnePow_add]
      exact mul_comm _ _)

/-- In degree `n` the isomorphism `reindexByIsoShift F k` is `(-1)^{kn}` times the identification of
`F^{k + n}` with `F^{n + k}`. -/
lemma reindexByIsoShift_hom_f {A : Type*} [Category A] [Preadditive A]
    (F : CochainComplex A ℤ) (k n : ℤ) :
    (reindexByIsoShift F k).hom.f n =
      (k * n).negOnePow • (F.XIsoOfEq (by lia : k + n = n + k)).hom :=
  rfl

/-- In degree `n` the inverse of `reindexByIsoShift F k` is `(-1)^{kn}` times the identification of
`F^{n + k}` with `F^{k + n}`. -/
lemma reindexByIsoShift_inv_f {A : Type*} [Category A] [Preadditive A]
    (F : CochainComplex A ℤ) (k n : ℤ) :
    (reindexByIsoShift F k).inv.f n =
      (k * n).negOnePow • (F.XIsoOfEq (by lia : k + n = n + k)).inv :=
  rfl

/-- The signs satisfy `(-1)^{kq} · (-1)^{pk} = (-1)^{k(p + q)}`. -/
lemma negOnePow_shift_summand_cancel (k p q : ℤ) :
    (k * q).negOnePow * (p * k).negOnePow = (k * (p + q)).negOnePow := by
  rw [mul_add, Int.negOnePow_add, mul_comm p k, mul_comm]

end CochainComplex

end
