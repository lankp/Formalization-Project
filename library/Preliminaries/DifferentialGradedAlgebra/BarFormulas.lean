/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Preliminaries.Categories.EqToHomAbsorption
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleComposition
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryProducts
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorLeftPropertyP
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.Combinatorics.Tuple
public import Preliminaries.DifferentialGradedAlgebra.BarResolution

/-!
# The differential of the bar construction on elements

For elements $a_1,\dots,a_p$ of a differential graded algebra `A` of homological degrees
$i_1,\dots,i_p$ and an element `u` of a differential graded `A`-module `U`, this file computes the
differential $\partial=\partial'+\partial''$ of the element
$r\otimes\tilde a_1\otimes\dots\otimes\tilde a_p\otimes u$ of the complex
$F(A,U)=\bigoplus_{p\ge0}R\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$, where $\widetilde A$ is
the cokernel of the unit of `A` ([Avr98, Theorem 3.1.1]).

## Main definitions

* `DifferentialGraded.LeftModule.stagesWord`: the element
  $\tilde a_1\otimes\dots\otimes\tilde a_p\otimes u$.
* `DifferentialGraded.LeftModule.resolutionWord`: the element
  $r\otimes\tilde a_1\otimes\dots\otimes\tilde a_p\otimes u$.

## Main results

* `DifferentialGraded.LeftModule.barD'_resolutionWord`: the part $\partial'$.
* `DifferentialGraded.LeftModule.barD''_resolutionWord`: the part $\partial''$.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Theorem 3.1.1.

## Tags

bar construction, differential
-/

@[expose] public section

universe u

open DirectSum DifferentialGradedAlgebra DifferentialGradedModule
open scoped TensorProduct

namespace DifferentialGraded.LeftModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, u} R} {U : LeftModule A}
  {V : DifferentialGradedModule.{u, u, u} A}

/-- The element $\tilde a_1\otimes\dots\otimes\tilde a_p\otimes u$ of
$(\Sigma\widetilde A)^{\otimes p}\otimes U$. -/
noncomputable def stagesWord : ∀ {p : ℕ}, (Fin p → A.A) → U.M → (barStages U p).M
  | 0, _, u => u
  | p + 1, a, u => stagesMk U p (a 0) (stagesWord (Fin.tail a) u)

/-- The element $\tilde a_1\otimes\dots\otimes\tilde a_{p+1}\otimes u$ is $\tilde a_1\otimes y$ for
$y=\tilde a_2\otimes\dots\otimes\tilde a_{p+1}\otimes u$. -/
theorem stagesWord_succ {p : ℕ} (a : Fin (p + 1) → A.A) (u : U.M) :
    stagesWord a u = stagesMk U p (a 0) (stagesWord (Fin.tail a) u) :=
  rfl

/-- If $m=1+k+l$, then $(-1)^mx=-(-1)^{-k}(-1)^lx$. -/
private theorem negOnePow_smul_neg_smul {N : Type*} [AddCommGroup N] {k l m : ℤ} (h : m = 1 + k + l)
    (x : N) : (m.negOnePow : ℤ) • x = -(((-k).negOnePow : ℤ) • (l.negOnePow : ℤ) • x) := by
  rw [smul_smul, ← neg_smul, ← Units.val_mul, ← Units.val_neg, h, Int.negOnePow_add,
    Int.negOnePow_add, Int.negOnePow_one, Int.negOnePow_neg, neg_mul, one_mul, neg_mul]

private theorem stagesMk_koszulSign {p : ℕ} {a : A.A} {i : ℤ} (ha : a ∈ A.grading (-i))
    (x : (barStages U p).M) :
    stagesMk U p (koszulSign A a) x = ((-i).negOnePow : ℤ) • stagesMk U p a x := by
  rw [koszulSign_of_mem ha, map_zsmul, LinearMap.smul_apply]

/-- The differential of $\tilde a_1\otimes\dots\otimes\tilde a_p\otimes u$, for $a_r$ of homological
degree $i_r$. -/
theorem stages_d_stagesWord {p : ℕ} (a : Fin p → A.A) (i : Fin p → ℤ)
    (ha : ∀ r, a r ∈ A.grading (-i r)) (u : U.M) :
    (barStages U p).d (stagesWord a u) =
      ∑ r : Fin p, ((r + 1 + ∑ s with s < r, i s : ℤ).negOnePow : ℤ) •
          stagesWord (Function.update a r (A.d (a r))) u +
        ((p + ∑ s, i s : ℤ).negOnePow : ℤ) • stagesWord a (U.d u) := by
  induction p with
  | zero =>
    have h : ((0 : ℕ) + ∑ s, i s : ℤ) = 0 := by simp
    rw [h, Int.negOnePow_zero, Units.val_one, Finset.univ_eq_empty, Finset.sum_empty]
    exact ((zero_add _).trans (one_smul ℤ (U.d u))).symm
  | succ p ih =>
    rw [stagesWord_succ, stages_d_stagesMk, ih (Fin.tail a) (Fin.tail i) fun r ↦ ha r.succ,
      stagesMk_koszulSign (ha 0),
      Fin.sum_univ_succ, map_add, map_sum, smul_add, Finset.smul_sum, sub_eq_add_neg, neg_add,
      ← Finset.sum_neg_distrib, add_assoc]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ ?_) ?_)
    · have h0 : ((0 : Fin (p + 1)) + 1 + ∑ s with s < (0 : Fin (p + 1)), i s : ℤ) = 1 := by simp
      rw [h0, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul, stagesWord_succ,
        Function.update_self, Fin.tail_update_zero]
    · rw [stagesWord_succ, Function.update_of_ne (Fin.succ_ne_zero r).symm, Fin.tail_update_succ,
        map_zsmul]
      refine (negOnePow_smul_neg_smul ?_ _).symm
      rw [Fin.sum_filter_lt_succ, Fin.val_succ]
      push_cast [Fin.tail]
      ring
    · rw [map_zsmul, stagesWord_succ]
      refine (negOnePow_smul_neg_smul ?_ _).symm
      rw [Fin.sum_univ_succ]
      push_cast [Fin.tail]
      ring

private theorem one_add_sum_le_castSucc_zero {p : ℕ} (i : Fin (p + 1 + 1) → ℤ) :
    ((0 : Fin (p + 1)) + 1 + ∑ s with s ≤ (0 : Fin (p + 1)).castSucc, i s : ℤ) = 1 + i 0 + 0 := by
  simp [Finset.sum_filter]

/-- The action of $-a_1$ on $\tilde a_2\otimes\dots\otimes\tilde a_p\otimes u$. -/
theorem neg_smul_stagesWord {p : ℕ} (a : Fin (p + 1) → A.A) (i : Fin (p + 1) → ℤ)
    (ha : ∀ r, a r ∈ A.grading (-i r)) (u : U.M) :
    -(a 0 • stagesWord (Fin.tail a) u) =
      ∑ r : Fin p, ((r + 1 + ∑ s with s ≤ r.castSucc, i s : ℤ).negOnePow : ℤ) •
          stagesWord (Fin.contractNth r.castSucc (· * ·) a) u +
        ((p + 1 + ∑ s : Fin p, i s.castSucc : ℤ).negOnePow : ℤ) •
          stagesWord (Fin.init a) (a (Fin.last p) • u) := by
  induction p with
  | zero =>
    have h : ((0 : ℕ) + 1 + ∑ s : Fin 0, i s.castSucc : ℤ) = 1 := by simp
    rw [h, Int.negOnePow_one, Finset.univ_eq_empty, Finset.sum_empty, Units.val_neg,
      Units.val_one, neg_one_zsmul]
    exact (zero_add _).symm
  | succ p ih =>
    have h2 : Fin.tail a 0 • stagesWord (Fin.tail (Fin.tail a)) u = -_ :=
      neg_eq_iff_eq_neg.1 (ih (Fin.tail a) (Fin.tail i) fun r ↦ ha r.succ)
    rw [stagesWord_succ, smul_stagesMk, h2, map_neg, sub_neg_eq_add, stagesMk_koszulSign (ha 0),
      koszulSign_of_mem (ha 0), smul_mul_assoc, map_zsmul, LinearMap.smul_apply, Fin.sum_univ_succ,
      map_add, map_sum, smul_add, Finset.smul_sum, neg_add, neg_add, ← Finset.sum_neg_distrib]
    refine Eq.trans ?_ (add_assoc _ _ _).symm
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ ?_) ?_)
    · rw [stagesWord_succ, Fin.castSucc_zero, Fin.tail_contractNth_zero]
      refine Eq.trans ?_ (negOnePow_smul_neg_smul (one_add_sum_le_castSucc_zero i) _).symm
      rw [Int.negOnePow_zero, Units.val_one, one_smul]
      exact congrArg (fun b ↦ -(((-i 0).negOnePow : ℤ) • stagesMk U p b _))
        (Fin.contractNth_apply_of_eq _ _ _ _ rfl).symm
    · rw [stagesWord_succ, map_zsmul, ← Fin.succ_castSucc, Fin.tail_contractNth_succ]
      refine (negOnePow_smul_neg_smul ?_ _).symm
      rw [Fin.sum_filter_le_succ, Fin.val_succ]
      push_cast [Fin.tail]
      ring
    · rw [map_zsmul, stagesWord_succ]
      refine (negOnePow_smul_neg_smul ?_ _).symm
      rw [Fin.sum_univ_succ, Fin.castSucc_zero]
      simp only [← Fin.succ_castSucc]
      push_cast [Fin.tail]
      ring

/-! ### The differential of $F(A,U)$ -/

section Resolution

variable {Q S : Type u} [CommRing Q] [CommRing S] [Algebra Q S]
  {B : DifferentialGradedAlgebra.{u, u} Q} (ε : B.Hom (degreeZero Q S)) {W : LeftModule B}

/-- The element $r\otimes a_1\otimes\dots\otimes a_p\otimes u$ of $F(A,U)$. -/
noncomputable def resolutionWord {p : ℕ} (r : S) (a : Fin p → B.A) (u : W.M) :
    BarCarrier (augmentationModule ε) W :=
  barMk (augmentationModule ε) W p ((show (augmentationModule ε).M from r) ⊗ₜ stagesWord a u)

/-- The part $\partial'$ of the differential of $F(A,U)$ ([Avr98, Theorem 3.1.1]):
$$\partial'(r\otimes a_1\otimes\dots\otimes a_p\otimes u)=
\sum_{t=1}^p(-1)^{t+i_1+\dots+i_{t-1}}r\otimes
a_1\otimes\dots\otimes\partial(a_t)\otimes\dots\otimes a_p\otimes u+(-1)^{p+i_1+\dots+i_p}r\otimes
a_1\otimes\dots\otimes a_p\otimes\partial(u).$$ -/
@[paper Avr98 "3.1.1" "(the differential, first part)"]
theorem barD'_resolutionWord {p : ℕ} (r : S) (a : Fin p → B.A) (i : Fin p → ℤ)
    (ha : ∀ r, a r ∈ B.grading (-i r)) (u : W.M) :
    barD' (augmentationModule ε) W (resolutionWord ε r a u) =
      ∑ t : Fin p, ((t + 1 + ∑ s with s < t, i s : ℤ).negOnePow : ℤ) •
          resolutionWord ε r (Function.update a t (B.d (a t))) u +
        ((p + ∑ s, i s : ℤ).negOnePow : ℤ) • resolutionWord ε r a (W.d u) := by
  rw [resolutionWord, barD'_barMk, tensorD_tmul, augmentationModule_d, LinearMap.zero_apply,
    TensorProduct.zero_tmul, zero_add, absKoszulSign_augmentationModule,
    stages_d_stagesWord a i ha u, TensorProduct.tmul_add, map_add, TensorProduct.tmul_sum, map_sum]
  simp only [TensorProduct.tmul_smul, map_zsmul, resolutionWord]

/-- An element `b` acts on the module defined by the augmentation from the right as multiplication
by its augmentation. -/
private theorem op_smul_augmentationModule (b : B.A) (r : S) :
    (MulOpposite.op b • (show (augmentationModule ε).M from r)) = r * ε.toAlgebraHom b := rfl

/-- The part $\partial''$ of the differential of $F(A,U)$ ([Avr98, Theorem 3.1.1]):
$$\partial''(r\otimes a_1\otimes\dots\otimes a_p\otimes u)=
r\epsilon(a_1)\otimes a_2\otimes\dots\otimes a_p\otimes u+
\sum_{t=1}^{p-1}(-1)^{t+i_1+\dots+i_t}r\otimes a_1\otimes\dots\otimes a_ta_{t+1}\otimes\dots\otimes
a_p\otimes u+(-1)^{p+i_1+\dots+i_{p-1}}r\otimes a_1\otimes\dots\otimes a_{p-1}\otimes a_pu.$$
The first term is zero if $a_1$ has positive degree. -/
@[paper Avr98 "3.1.1" "(the differential, second part)"]
theorem barD''_resolutionWord {p : ℕ} (r : S) (a : Fin (p + 1) → B.A) (i : Fin (p + 1) → ℤ)
    (ha : ∀ r, a r ∈ B.grading (-i r)) (u : W.M) :
    barD'' (augmentationModule ε) W (resolutionWord ε r a u) =
      resolutionWord ε (r * ε.toAlgebraHom (a 0)) (Fin.tail a) u +
        (∑ t : Fin p, ((t + 1 + ∑ s with s ≤ t.castSucc, i s : ℤ).negOnePow : ℤ) •
          resolutionWord ε r (Fin.contractNth t.castSucc (· * ·) a) u +
        ((p + 1 + ∑ s : Fin p, i s.castSucc : ℤ).negOnePow : ℤ) •
          resolutionWord ε r (Fin.init a) (a (Fin.last p) • u)) := by
  rw [resolutionWord, barD''_barMk_succ]
  refine (congrArg (barMk _ W p) (stagesBoundary_tmul _ W p _ (a 0) _)).trans ?_
  rw [absKoszulSign_augmentationModule, sub_eq_add_neg, ← TensorProduct.tmul_neg,
    neg_smul_stagesWord a i ha u, map_add, TensorProduct.tmul_add, map_add, TensorProduct.tmul_sum,
    map_sum]
  simp only [TensorProduct.tmul_smul, map_zsmul, resolutionWord, op_smul_augmentationModule]

end Resolution

end DifferentialGraded.LeftModule
