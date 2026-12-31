/-
Added to AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316, by Pat Lank:
StacksFrontier/Algebra/DifferentialGraded/Module/KoszulSign.lean
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.RegularModule
public import Preliminaries.DifferentialGradedAlgebra.TensorProduct

/-!
# The sign operator of a differential graded module

The sign operators $a\mapsto(-1)^{|a|}a$ of a differential graded algebra and
$v\mapsto(-1)^{|v|}v$ of a right differential graded module are compatible with products, the
action and homomorphisms, and they anticommute with the differentials.

## Main definitions

* `DifferentialGradedModule.absKoszulSign`: the sign operator
-/

@[expose] public section

open DifferentialGradedAlgebra DifferentialGradedModule

universe u

namespace DifferentialGradedAlgebra

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, u} R}

/-- On the elements of degree `p` of a differential graded algebra, the sign map
$a\mapsto(-1)^{|a|}a$ is the multiplication by $(-1)^p$. -/
theorem koszulSign_of_mem {p : ℤ} {a : A.A} (ha : a ∈ A.grading p) :
    koszulSign A a = (p.negOnePow : ℤ) • a :=
  koszulSign_apply_coe A p ⟨a, ha⟩

/-- The sign map $a\mapsto(-1)^{|a|}a$ of a differential graded algebra fixes the unit. -/
@[simp]
theorem koszulSign_one : koszulSign A 1 = 1 := by
  rw [koszulSign_of_mem SetLike.GradedOne.one_mem]
  simp

end DifferentialGradedAlgebra

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, u} R}

/-- The operator $v\mapsto(-1)^{|v|}v$ on a differential graded module. -/
noncomputable def absKoszulSign (V : DifferentialGradedModule.{u, u, u} A) : V.M →ₗ[R] V.M :=
  (DirectSum.toModule R ℤ V.M fun p ↦ (p.negOnePow : ℤ) • (V.grading p).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv V.grading).toLinearMap

/-- The sign operator is $(-1)^p$ on `V^p`. -/
theorem absKoszulSign_apply_coe (V : DifferentialGradedModule.{u, u, u} A) (p : ℤ)
    (v : V.grading p) : absKoszulSign V v = (p.negOnePow : ℤ) • (v : V.M) := by
  simp [absKoszulSign, DirectSum.toModule_lof]

variable {V : DifferentialGradedModule.{u, u, u} A}

/-- The sign operator is $(-1)^p$ on `V^p`. -/
theorem absKoszulSign_of_mem {p : ℤ} {v : V.M} (hv : v ∈ V.grading p) :
    absKoszulSign V v = (p.negOnePow : ℤ) • v :=
  absKoszulSign_apply_coe V p ⟨v, hv⟩

/-- The sign map $v\mapsto(-1)^{|v|}v$ of a differential graded module is an involution. -/
@[simp]
theorem absKoszulSign_absKoszulSign (v : V.M) : absKoszulSign V (absKoszulSign V v) = v := by
  induction v using DirectSum.Decomposition.inductionOn V.grading with
  | zero => simp
  | add v v' hv hv' => rw [map_add, map_add, hv, hv']
  | @homogeneous p v =>
    rw [absKoszulSign_of_mem v.2, map_zsmul, absKoszulSign_of_mem v.2, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]

/-- Homomorphisms commute with the automorphism $v\mapsto(-1)^{|v|}v$. -/
theorem absKoszulSign_map {V' : DifferentialGradedModule.{u, u, u} A} (β : V ⟶ V') (v : V.M) :
    absKoszulSign V' (β.toFun v) = β.toFun (absKoszulSign V v) := by
  induction v using DirectSum.Decomposition.inductionOn V.grading with
  | zero => simp
  | add v v' hv hv' => rw [map_add, map_add, hv, hv', map_add, map_add]
  | @homogeneous p v =>
    rw [absKoszulSign_of_mem v.2, absKoszulSign_of_mem (β.map_grading p v v.2), map_zsmul]

/-- The sign map of a right differential graded module is compatible with the action:
$(-1)^{|va|}va=\bigl((-1)^{|v|}v\bigr)\bigl((-1)^{|a|}a\bigr)$, extended additively to all
elements. -/
theorem absKoszulSign_op_smul (v : V.M) (a : A.A) :
    absKoszulSign V (MulOpposite.op a • v) =
      MulOpposite.op (koszulSign A a) • absKoszulSign V v := by
  induction v using DirectSum.Decomposition.inductionOn V.grading with
  | zero => simp
  | add v v' hv hv' => rw [smul_add, map_add, hv, hv', map_add, smul_add]
  | @homogeneous p v =>
    induction a using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp
    | add a a' ha ha' =>
      rw [MulOpposite.op_add, add_smul, map_add, ha, ha', map_add, MulOpposite.op_add, add_smul]
    | @homogeneous q a =>
      rw [absKoszulSign_of_mem (V.smul_mem p q v a v.2 a.2), absKoszulSign_of_mem v.2,
        koszulSign_of_mem a.2, MulOpposite.op_smul, smul_assoc,
        smul_comm (MulOpposite.op a.1) (p.negOnePow : ℤ) v.1, smul_smul, Int.negOnePow_add,
        Units.val_mul, mul_comm (p.negOnePow : ℤ)]

/-- The sign map $v\mapsto(-1)^{|v|}v$ of a differential graded module anticommutes with the
differential. -/
theorem absKoszulSign_d (v : V.M) : absKoszulSign V (V.d v) = -V.d (absKoszulSign V v) := by
  induction v using DirectSum.Decomposition.inductionOn V.grading with
  | zero => simp
  | add v v' hv hv' => rw [map_add, map_add, hv, hv', map_add, map_add, neg_add]
  | @homogeneous p v =>
    rw [absKoszulSign_of_mem v.2, absKoszulSign_of_mem (V.d_mem p v v.2), map_zsmul,
      Int.negOnePow_succ, Units.val_neg, neg_smul]

/-- The Leibniz rule $d(va)=dv\,a+(-1)^{|v|}v\,da$. -/
theorem d_op_smul_eq_absKoszulSign (v : V.M) (a : A.A) :
    V.d (MulOpposite.op a • v) =
      MulOpposite.op a • V.d v + MulOpposite.op (A.d a) • absKoszulSign V v := by
  induction v using DirectSum.Decomposition.inductionOn V.grading with
  | zero => simp
  | add v v' hv hv' => simp only [smul_add, map_add, hv, hv']; abel
  | @homogeneous p v =>
    induction a using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp
    | add a a' ha ha' => simp only [MulOpposite.op_add, add_smul, map_add, ha, ha']; abel
    | @homogeneous q a =>
      rw [V.leibniz p q v a v.2 a.2, absKoszulSign_of_mem v.2, smul_comm (p.negOnePow : ℤ)]

end DifferentialGradedModule

namespace DifferentialGradedAlgebra

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, u} R}

/-- The sign map $a\mapsto(-1)^{|a|}a$ of a differential graded algebra is multiplicative. -/
theorem koszulSign_mul (a b : A.A) : koszulSign A (a * b) = koszulSign A a * koszulSign A b :=
  absKoszulSign_op_smul (V := regularModule A) a b

/-- The sign map $a\mapsto(-1)^{|a|}a$ of a differential graded algebra is an involution. -/
@[simp]
theorem koszulSign_koszulSign (a : A.A) : koszulSign A (koszulSign A a) = a :=
  absKoszulSign_absKoszulSign (V := regularModule A) a

/-- The sign map $a\mapsto(-1)^{|a|}a$ of a differential graded algebra anticommutes with the
differential. -/
theorem koszulSign_d (a : A.A) : koszulSign A (A.d a) = -A.d (koszulSign A a) :=
  absKoszulSign_d (V := regularModule A) a

/-- The Leibniz rule $d(ab)=da\,b+(-1)^{|a|}a\,db$. -/
theorem d_mul_eq_koszulSign (a b : A.A) : A.d (a * b) = A.d a * b + koszulSign A a * A.d b :=
  d_op_smul_eq_absKoszulSign (V := regularModule A) a b

end DifferentialGradedAlgebra
