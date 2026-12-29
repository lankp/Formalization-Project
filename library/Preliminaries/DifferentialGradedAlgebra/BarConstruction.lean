/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DifferentialGradedAlgebra.BarStage
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryCoproducts
public import Preliminaries.Tags.Attribute

/-!
# The bar construction

Let `A` be a differential graded algebra over a commutative ring `R`, let
$\widetilde A=\operatorname{Coker}(R\to A)$, let `U` be a left and `V` a right differential graded
`A`-module.  This file defines the complex
$$\bigoplus_{p\ge0}V\otimes_R\underbrace{\Sigma\widetilde A\otimes_R\dots
  \otimes_R\Sigma\widetilde A}_{p}\otimes_RU$$
with the differential $\partial=\partial'+\partial''$, where $\partial'$ is the tensor differential
and $\partial''$ is induced by the products of neighbouring factors.  For $V=A$ it is the bar
construction $B(A,U)$ of [Avr98, Construction 3.1.4], a left differential graded `A`-module with an
augmentation $\pi\colon B(A,U)\to U$ and a homotopy `σ` with
$\partial\sigma+\sigma\partial=\operatorname{id}-\iota\pi$.

## Main definitions

* `DifferentialGraded.LeftModule.barStages`: the left modules
  $(\Sigma\widetilde A)^{\otimes p}\otimes U$.
* `DifferentialGraded.LeftModule.barD`: the differential $\partial'+\partial''$.
* `DifferentialGraded.LeftModule.bar`: the left differential graded module $B(A,U)$.
* `DifferentialGraded.LeftModule.barAugmentation`, `…barUnit`, `…barContraction`: the maps `π`, `ι`
  and `σ`.

## Main results

* `DifferentialGraded.LeftModule.barD_barD`: the differential has square zero.
* `DifferentialGraded.LeftModule.barD_barContraction`: the homotopy.

## Implementation notes

The factors $\Sigma\widetilde A$ are adjoined one at a time from the left: with
$Y_0=U$ and $Y_{p+1}=\Sigma\widetilde A\otimes_RY_p$, a left module by `barStage`, the part
$\partial''$ is $v\otimes\tilde a\otimes y\mapsto(-1)^{|v|}(va\otimes y-v\otimes ay)$ for
$y\in Y_p$, where $ay$ contains the remaining terms of the printed sum.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Construction 3.1.4.

## Tags

bar construction, differential graded module, standard resolution
-/

@[expose] public section

universe u

open DirectSum DifferentialGradedAlgebra DifferentialGradedModule
open scoped TensorProduct

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, u} R}
  {V : DifferentialGradedModule.{u, u, u} A}

/-- On the elements `v` of degree `p` of a differential graded module, the sign map
$v\mapsto(-1)^{|v|}v$ is the multiplication by $(-1)^p$. -/
theorem absKoszulSign_of_mem {p : ℤ} {v : V.M} (hv : v ∈ V.grading p) :
    absKoszulSign V v = (p.negOnePow : ℤ) • v :=
  absKoszulSign_apply_coe V p ⟨v, hv⟩

/-- The sign map $v\mapsto(-1)^{|v|}v$ of a differential graded module is an involution. -/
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

namespace DifferentialGraded.LeftModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, u} R} (Y : LeftModule A)
  (V : DifferentialGradedModule.{u, u, u} A)

/-! ### The differential of $V\otimes_RY$ and the boundary -/

/-- The tensor differential of $V\otimes_RY$, $v\otimes y\mapsto\partial v\otimes y+(-1)^{|v|}
v\otimes\partial y$. -/
noncomputable def tensorD : Module.End R (V.M ⊗[R] Y.M) :=
  absModDifferential V Y.toBase

/-- The tensor differential of $V\otimes_RY$ sends $v\otimes y$ to
$\partial v\otimes y+(-1)^{|v|}v\otimes\partial y$. -/
theorem tensorD_tmul (v : V.M) (y : Y.M) :
    tensorD Y V (v ⊗ₜ y) = V.d v ⊗ₜ[R] y + absKoszulSign V v ⊗ₜ[R] Y.d y :=
  rfl

/-- The element $\tilde a\otimes y$ of $\Sigma\widetilde A\otimes_RY$. -/
noncomputable def stageMk : A.A →ₗ[R] Y.M →ₗ[R] (barStage Y).M :=
  TensorProduct.mk R (A.A ⧸ unitRange A) Y.M ∘ₗ toUnitCokernel A

/-- The element $\tilde1\otimes y$ of $\Sigma\widetilde A\otimes_RY$ is zero. -/
theorem stageMk_one (y : Y.M) : stageMk Y 1 y = 0 := by
  have h : toUnitCokernel A 1 = 0 := by simpa using toUnitCokernel_smul_one (A := A) (1 : R)
  exact (congrArg (· ⊗ₜ[R] y) h).trans (TensorProduct.zero_tmul _ _)

/-- The differential of $\Sigma\widetilde A\otimes_RY$ sends $\tilde a\otimes y$ to
$-\widetilde{\partial a}\otimes y-(-1)^{|a|}\tilde a\otimes\partial y$. -/
theorem barStage_d_stageMk (a : A.A) (y : Y.M) :
    (barStage Y).d (stageMk Y a y) = -stageMk Y (A.d a) y - stageMk Y (koszulSign A a) (Y.d y) :=
  barStageBase_d_tmul Y a y

/-- The action of `A` on $\Sigma\widetilde A\otimes_RY$ is $a\cdot(\tilde a'\otimes
y)=(-1)^{|a|}(\widetilde{aa'}\otimes y-\tilde a\otimes a'y)$. -/
theorem smul_stageMk (a a' : A.A) (y : Y.M) :
    a • stageMk Y a' y = stageMk Y (koszulSign A a * a') y - stageMk Y (koszulSign A a) (a' • y) :=
  barStageAct_tmul Y a a' y

/-- An equality of linear maps on $\Sigma\widetilde A\otimes_RY$ is checked on the elements
$\tilde a\otimes y$. -/
theorem barStage_ext {N : Type*} [AddCommGroup N] [Module R N] {f g : (barStage Y).M →ₗ[R] N}
    (h : ∀ a y, f (stageMk Y a y) = g (stageMk Y a y)) : f = g :=
  unitCokernel_tensor_ext Y h

/-- **The boundary** $V\otimes_R\Sigma\widetilde A\otimes_RY\to V\otimes_RY$ of the bar
construction, $v\otimes\tilde a\otimes y\mapsto(-1)^{|v|}(va\otimes y-v\otimes ay)$. -/
noncomputable def boundary : V.M ⊗[R] (barStage Y).M →ₗ[R] V.M ⊗[R] Y.M :=
  barBoundary Y V

/-- The boundary $V\otimes_R\Sigma\widetilde A\otimes_RY\to V\otimes_RY$ sends
$v\otimes\tilde a\otimes y$ to $(-1)^{|v|}(va\otimes y-v\otimes ay)$. -/
theorem boundary_tmul (v : V.M) (a : A.A) (y : Y.M) :
    boundary Y V (v ⊗ₜ stageMk Y a y) =
      (MulOpposite.op a • absKoszulSign V v) ⊗ₜ[R] y - absKoszulSign V v ⊗ₜ[R] (a • y) :=
  rfl

/-- An equality of linear maps on $V\otimes_R\Sigma\widetilde A\otimes_RY$ is checked on the
elements $v\otimes\tilde a\otimes y$. -/
theorem tensor_barStage_ext {N : Type*} [AddCommGroup N] [Module R N]
    {f g : V.M ⊗[R] (barStage Y).M →ₗ[R] N}
    (h : ∀ v a y, f (v ⊗ₜ stageMk Y a y) = g (v ⊗ₜ stageMk Y a y)) : f = g :=
  TensorProduct.ext (LinearMap.ext fun v ↦ barStage_ext Y fun a y ↦ h v a y)

/-- "$\partial'\partial''+\partial''\partial'=0$" ([Avr98, Construction 3.1.4]). -/
theorem tensorD_boundary (x : V.M ⊗[R] (barStage Y).M) :
    tensorD Y V (boundary Y V x) = -boundary Y V (tensorD (barStage Y) V x) := by
  refine LinearMap.congr_fun (f := tensorD Y V ∘ₗ boundary Y V)
    (g := -(boundary Y V ∘ₗ tensorD (barStage Y) V)) (tensor_barStage_ext Y V fun v a y ↦ ?_) x
  simp only [LinearMap.comp_apply,
    LinearMap.neg_apply, tensorD_tmul, barStage_d_stageMk, boundary_tmul, map_sub, map_add,
    TensorProduct.tmul_sub, TensorProduct.tmul_neg, map_neg, d_op_smul_eq_absKoszulSign,
    d_smul_eq_koszulSign, absKoszulSign_op_smul, absKoszulSign_absKoszulSign, absKoszulSign_d,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.neg_tmul, smul_neg]
  abel

/-- "$\partial''\partial''=0$" ([Avr98, Construction 3.1.4]). -/
theorem boundary_boundary (x : V.M ⊗[R] (barStage (barStage Y)).M) :
    boundary Y V (boundary (barStage Y) V x) = 0 := by
  refine LinearMap.congr_fun (f := boundary Y V ∘ₗ boundary (barStage Y) V) (g := 0)
    (TensorProduct.ext (LinearMap.ext fun v ↦ barStage_ext (barStage Y) fun a w ↦ ?_)) x
  refine LinearMap.congr_fun (f := boundary Y V ∘ₗ boundary (barStage Y) V ∘ₗ
    TensorProduct.mk R V.M _ v ∘ₗ stageMk (barStage Y) a) (g := 0)
    (barStage_ext Y fun b y ↦ ?_) w
  simp only [TensorProduct.mk_apply, LinearMap.comp_apply, LinearMap.zero_apply, boundary_tmul,
    map_sub, smul_stageMk, TensorProduct.tmul_sub, absKoszulSign_op_smul,
    absKoszulSign_absKoszulSign, MulOpposite.op_mul, mul_smul]
  abel

variable {V} in
/-- The boundary is natural in `V`. -/
theorem boundary_rTensor {V' : DifferentialGradedModule.{u, u, u} A} (β : V ⟶ V')
    (x : V.M ⊗[R] (barStage Y).M) :
    boundary Y V' (β.toFun.rTensor _ x) = β.toFun.rTensor _ (boundary Y V x) := by
  refine LinearMap.congr_fun (f := boundary Y V' ∘ₗ β.toFun.rTensor _)
    (g := β.toFun.rTensor _ ∘ₗ boundary Y V) (tensor_barStage_ext Y V fun v a y ↦ ?_) x
  have hsmul (v : V.M) : MulOpposite.op a • β.toFun v = β.toFun (MulOpposite.op a • v) :=
    (β.map_smul _ _).symm
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, boundary_tmul, map_sub,
    absKoszulSign_map, hsmul]

/-! ### The complex $\bigoplus_pV\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$ -/

variable (U : LeftModule A)

/-- The left module $(\Sigma\widetilde A)^{\otimes p}\otimes U$. -/
noncomputable def barStages : ℕ → LeftModule A
  | 0 => U
  | p + 1 => barStage (barStages p)

/-- The element $\tilde a\otimes y$ of $(\Sigma\widetilde A)^{\otimes(p+1)}\otimes U$, for `y` in
$(\Sigma\widetilde A)^{\otimes p}\otimes U$. -/
noncomputable def stagesMk (p : ℕ) :
    A.A →ₗ[R] (barStages U p).M →ₗ[R] (barStages U (p + 1)).M :=
  stageMk (barStages U p)

/-- For `y` in $(\Sigma\widetilde A)^{\otimes p}\otimes U$, the differential of $\tilde a\otimes y$
in $(\Sigma\widetilde A)^{\otimes(p+1)}\otimes U$ is $-\widetilde{\partial a}\otimes
y-(-1)^{|a|}\tilde a\otimes\partial y$. -/
theorem stages_d_stagesMk (p : ℕ) (a : A.A) (y : (barStages U p).M) :
    (barStages U (p + 1)).d (stagesMk U p a y) =
      -stagesMk U p (A.d a) y - stagesMk U p (koszulSign A a) ((barStages U p).d y) :=
  barStage_d_stageMk (barStages U p) a y

/-- For `y` in $(\Sigma\widetilde A)^{\otimes p}\otimes U$, the action of `A` on
$(\Sigma\widetilde A)^{\otimes(p+1)}\otimes U$ is $a\cdot(\tilde a'\otimes
y)=(-1)^{|a|}(\widetilde{aa'}\otimes y-\tilde a\otimes a'y)$. -/
theorem smul_stagesMk (p : ℕ) (a a' : A.A) (y : (barStages U p).M) :
    a • stagesMk U p a' y =
      stagesMk U p (koszulSign A a * a') y - stagesMk U p (koszulSign A a) (a' • y) :=
  smul_stageMk (barStages U p) a a' y

variable {U} in
/-- Two linear maps on $(\Sigma\widetilde A)^{\otimes(p+1)}\otimes U$ are equal if they agree on the
elements $\tilde a\otimes y$ with `y` in $(\Sigma\widetilde A)^{\otimes p}\otimes U$. -/
theorem stages_ext {p : ℕ} {N : Type*} [AddCommGroup N] [Module R N]
    {f g : (barStages U (p + 1)).M →ₗ[R] N}
    (h : ∀ a y, f (stagesMk U p a y) = g (stagesMk U p a y)) : f = g :=
  barStage_ext (barStages U p) h

/-- The boundary $\delta^{p+1}\colon V\otimes(\Sigma\widetilde A)^{\otimes(p+1)}\otimes U\to
V\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$ of the standard complex, with signs. -/
noncomputable def stagesBoundary (p : ℕ) :
    V.M ⊗[R] (barStages U (p + 1)).M →ₗ[R] V.M ⊗[R] (barStages U p).M :=
  boundary (barStages U p) V

/-- For `y` in $(\Sigma\widetilde A)^{\otimes p}\otimes U$, the boundary $V\otimes(\Sigma\widetilde
A)^{\otimes(p+1)}\otimes U\to V\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$ sends
$v\otimes\tilde a\otimes y$ to $(-1)^{|v|}(va\otimes y-v\otimes ay)$. -/
theorem stagesBoundary_tmul (p : ℕ) (v : V.M) (a : A.A) (y : (barStages U p).M) :
    stagesBoundary V U p (v ⊗ₜ stagesMk U p a y) =
      (MulOpposite.op a • absKoszulSign V v) ⊗ₜ[R] y - absKoszulSign V v ⊗ₜ[R] (a • y) :=
  rfl

/-- The boundary $V\otimes(\Sigma\widetilde A)^{\otimes(p+1)}\otimes U\to V\otimes(\Sigma\widetilde
A)^{\otimes p}\otimes U$ anticommutes with the tensor differentials. -/
theorem tensorD_stagesBoundary (p : ℕ) (x : V.M ⊗[R] (barStages U (p + 1)).M) :
    tensorD (barStages U p) V (stagesBoundary V U p x) =
      -stagesBoundary V U p (tensorD (barStages U (p + 1)) V x) :=
  tensorD_boundary (barStages U p) V x

/-- The composite of two consecutive boundaries $V\otimes(\Sigma\widetilde A)^{\otimes(p+2)}\otimes
U\to V\otimes(\Sigma\widetilde A)^{\otimes(p+1)}\otimes U\to V\otimes(\Sigma\widetilde A)^{\otimes
p}\otimes U$ is zero. -/
theorem stagesBoundary_stagesBoundary (p : ℕ) (x : V.M ⊗[R] (barStages U (p + 2)).M) :
    stagesBoundary V U p (stagesBoundary V U (p + 1) x) = 0 :=
  boundary_boundary (barStages U p) V x

/-- The complex $V\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$ with the tensor differential. -/
noncomputable def barSummand (p : ULift.{u} ℕ) :
    DifferentialGradedModule.{u, u, u} (degreeZero R R) :=
  absoluteTensorModule V (barStages U p.down).toBase

/-- The elements of degree `n` of the `p`-th summand of the bar construction are those of the tensor
product $V\otimes_R\bigl((\Sigma\widetilde A)^{\otimes p}\otimes U\bigr)$. -/
theorem barSummand_grading (p : ULift.{u} ℕ) (n : ℤ) :
    (barSummand V U p).grading n = absModGrading V (barStages U p.down).toBase n :=
  rfl

/-- The differential of the `p`-th summand of the bar construction is the tensor differential of
$V\otimes_R\bigl((\Sigma\widetilde A)^{\otimes p}\otimes U\bigr)$. -/
theorem barSummand_d (p : ULift.{u} ℕ) :
    (barSummand V U p).d = absModDifferential V (barStages U p.down).toBase :=
  rfl

/-- The underlying module of the bar construction,
$\bigoplus_pV\otimes\Sigma\widetilde A\otimes\dots\otimes\Sigma\widetilde A\otimes U$.  An
abbreviation, so that the module structure of a direct sum applies. -/
abbrev BarCarrier : Type u :=
  ⨁ p : ULift.{u} ℕ, V.M ⊗[R] (barStages U p.down).M

/-- The inclusion of the `p`-th summand. -/
noncomputable def barMk (p : ℕ) : V.M ⊗[R] (barStages U p).M →ₗ[R] BarCarrier V U :=
  DirectSum.lof R (ULift.{u} ℕ) (fun p ↦ V.M ⊗[R] (barStages U p.down).M) ⟨p⟩

variable {V U} in
/-- An equality of linear maps on the bar construction is checked on the summands. -/
theorem barCarrier_ext {N : Type*} [AddCommGroup N] [Module R N] {f g : BarCarrier V U →ₗ[R] N}
    (h : ∀ p x, f (barMk V U p x) = g (barMk V U p x)) : f = g :=
  DirectSum.linearMap_ext R fun p ↦ LinearMap.ext fun x ↦ h p.down x

/-- The part $\partial''$ of the differential of the bar construction, induced by the boundary of
the standard complex. -/
noncomputable def barD'' : Module.End R (BarCarrier V U) :=
  DirectSum.toModule R (ULift.{u} ℕ) _ fun
    | ⟨0⟩ => 0
    | ⟨p + 1⟩ => barMk V U p ∘ₗ stagesBoundary V U p

/-- The part $\partial'$ of the differential of the bar construction, the tensor differential. -/
noncomputable def barD' : Module.End R (BarCarrier V U) :=
  DirectSum.toModule R (ULift.{u} ℕ) _ fun p ↦ barMk V U p.down ∘ₗ tensorD (barStages U p.down) V

/-- **The differential of the bar construction**, $\partial=\partial'+\partial''$. -/
noncomputable def barD : Module.End R (BarCarrier V U) :=
  barD' V U + barD'' V U

/-- The part $\partial'$ of the differential of the bar construction maps the `p`-th summand to
itself, by the tensor differential. -/
theorem barD'_barMk (p : ℕ) (x : V.M ⊗[R] (barStages U p).M) :
    barD' V U (barMk V U p x) = barMk V U p (tensorD (barStages U p) V x) :=
  DirectSum.toModule_lof R _ _

/-- The part $\partial''$ of the differential of the bar construction is zero on the summand
$V\otimes U$. -/
theorem barD''_barMk_zero (x : V.M ⊗[R] (barStages U 0).M) : barD'' V U (barMk V U 0 x) = 0 :=
  DirectSum.toModule_lof R (⟨0⟩ : ULift.{u} ℕ) _

/-- The part $\partial''$ of the differential of the bar construction maps the summand of index
`p + 1` to that of index `p`, by the boundary of the standard complex. -/
theorem barD''_barMk_succ (p : ℕ) (x : V.M ⊗[R] (barStages U (p + 1)).M) :
    barD'' V U (barMk V U (p + 1) x) = barMk V U p (stagesBoundary V U p x) :=
  DirectSum.toModule_lof R (⟨p + 1⟩ : ULift.{u} ℕ) _

/-- On the `p`-th summand of the bar construction, the differential is the sum of the tensor
differential and of $\partial''$. -/
theorem barD_barMk (p : ℕ) (x : V.M ⊗[R] (barStages U p).M) :
    barD V U (barMk V U p x) =
      barMk V U p (tensorD (barStages U p) V x) + barD'' V U (barMk V U p x) := by
  rw [barD, LinearMap.add_apply, barD'_barMk]

/-- The tensor differential of $V\otimes_RY$ has square zero. -/
theorem tensorD_tensorD (x : V.M ⊗[R] Y.M) : tensorD Y V (tensorD Y V x) = 0 :=
  LinearMap.congr_fun (absModDifferential_sq V Y.toBase) x

/-- The differential of the bar construction has square zero. -/
theorem barD_barD (x : BarCarrier V U) : barD V U (barD V U x) = 0 := by
  refine LinearMap.congr_fun (f := barD V U ∘ₗ barD V U) (g := 0) (barCarrier_ext fun p x ↦ ?_) x
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  rcases p with _ | _ | p
  · simp only [barD, LinearMap.add_apply, barD'_barMk, barD''_barMk_zero, add_zero,
      tensorD_tensorD, map_zero]
  · simp only [barD, LinearMap.add_apply, barD'_barMk, barD''_barMk_zero, barD''_barMk_succ,
      add_zero, map_add, tensorD_tensorD, map_zero, zero_add, tensorD_stagesBoundary, map_neg,
      add_neg_cancel]
  · simp only [barD, LinearMap.add_apply, barD'_barMk, barD''_barMk_succ, map_add,
      tensorD_tensorD, map_zero, zero_add, tensorD_stagesBoundary, map_neg,
      stagesBoundary_stagesBoundary, add_zero, add_neg_cancel]

/-- The elements of degree `n` of the bar construction. -/
noncomputable def barGrading (n : ℤ) : Submodule R (BarCarrier V U) :=
  directSumGrading (barSummand V U) n

variable {V U} in
/-- An element of the bar construction has degree `n` if and only if its components do. -/
theorem mem_barGrading_iff {n : ℤ} {x : BarCarrier V U} :
    x ∈ barGrading V U n ↔ ∀ p, x p ∈ absModGrading V (barStages U p.down).toBase n :=
  mem_directSumGrading _

/-- The inclusion of the `p`-th summand $V\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$ in the
bar construction preserves degrees. -/
theorem barMk_mem {p : ℕ} {n : ℤ} {x : V.M ⊗[R] (barStages U p).M}
    (hx : x ∈ absModGrading V (barStages U p).toBase n) : barMk V U p x ∈ barGrading V U n :=
  lof_mem_directSumGrading (barSummand V U) ⟨p⟩ hx

variable {V U} in
/-- A linear map on $\bigoplus_pV\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$ maps the
elements of degree `n` into a submodule `S` if it does so for the elements $v\otimes y$ of the
summands with `v` and `y` homogeneous. -/
theorem barGrading_le_comap {N : Type*} [AddCommGroup N] [Module R N] {n : ℤ}
    {f : BarCarrier V U →ₗ[R] N} {S : Submodule R N}
    (h : ∀ p i j v y, v ∈ V.grading i → y ∈ (barStages U p).grading j → i + j = n →
      f (barMk V U p (v ⊗ₜ y)) ∈ S) : barGrading V U n ≤ S.comap f := by
  classical
  intro x hx
  rw [Submodule.mem_comap, ← DirectSum.sum_support_of x, map_sum]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  have hxp : x p ∈ absModGrading V (barStages U p.down).toBase n := hx p
  refine (Submodule.span_le (p := S.comap (f ∘ₗ barMk V U p.down))).2 ?_ hxp
  rintro _ ⟨i, j, v, y, hv, hy, hij, rfl⟩
  exact h p.down i j v y hv hy hij

variable {V} in
private theorem boundary_tmul_stageMk_mem {p i j : ℤ} {v : V.M} (hv : v ∈ V.grading p) {a : A.A}
    (ha : a ∈ A.grading (i + 1)) {y : Y.M} (hy : y ∈ Y.grading j) :
    boundary Y V (v ⊗ₜ stageMk Y a y) ∈ absModGrading V Y.toBase (p + (i + j) + 1) := by
  have hsv : absKoszulSign V v ∈ V.grading p := by
    rw [absKoszulSign_of_mem hv]
    exact zsmul_mem hv _
  have key {p' q' : ℤ} (h : p' + q' = p + (i + j) + 1) {v : V.M} (hv : v ∈ V.grading p')
      {z : Y.M} (hz : z ∈ Y.grading q') :
      v ⊗ₜ[R] z ∈ absModGrading V Y.toBase (p + (i + j) + 1) :=
    h ▸ absModTmul_mem V Y.toBase p' q' v z hv hz
  refine (boundary_tmul Y V v a y).symm ▸ sub_mem (key ?_ (V.smul_mem _ _ _ a hsv ha) hy)
    (key ?_ hsv (Y.smul_mem _ _ a y ha hy)) <;> lia

/-- The boundary $V\otimes_R\Sigma\widetilde A\otimes_RY\to V\otimes_RY$ raises the degree by
one. -/
theorem boundary_mem {n : ℤ} {x : V.M ⊗[R] (barStage Y).M}
    (hx : x ∈ absModGrading V (barStage Y).toBase n) :
    boundary Y V x ∈ absModGrading V Y.toBase (n + 1) := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  | mem x hx =>
    obtain ⟨p, q, v, w, hv, hw, rfl, rfl⟩ := hx
    replace hw : w ∈ absModGrading ((unitCokernel A).shift 1) Y.toBase q := hw
    induction hw using Submodule.span_induction with
    | zero =>
      have h : boundary Y V (v ⊗ₜ (0 : (barStage Y).M)) = 0 := by
        rw [TensorProduct.tmul_zero, map_zero]
      exact h.symm ▸ zero_mem _
    | add w w' _ _ hw hw' =>
      have h : boundary Y V (v ⊗ₜ ((w + w' : (barStage Y).M))) =
          boundary Y V (v ⊗ₜ (show (barStage Y).M from w)) +
            boundary Y V (v ⊗ₜ (show (barStage Y).M from w')) := by
        rw [TensorProduct.tmul_add, map_add]
      exact h.symm ▸ add_mem hw hw'
    | smul r w _ hw =>
      have h : boundary Y V (v ⊗ₜ ((r • w : (barStage Y).M))) =
          r • boundary Y V (v ⊗ₜ (show (barStage Y).M from w)) := by
        rw [TensorProduct.tmul_smul, map_smul]
      exact h.symm ▸ Submodule.smul_mem _ r hw
    | mem w hw =>
      obtain ⟨i, j, b, y, ⟨a, ha, rfl⟩, hy, rfl, rfl⟩ := hw
      exact boundary_tmul_stageMk_mem Y hv ha hy

/-- The differential of the bar construction raises the degree by one. -/
theorem barD_mem {n : ℤ} {x : BarCarrier V U} (hx : x ∈ barGrading V U n) :
    barD V U x ∈ barGrading V U (n + 1) := by
  classical
  rw [← DirectSum.sum_support_of x, map_sum]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  have hxp : x p ∈ absModGrading V (barStages U p.down).toBase n := hx p
  change barD' V U (barMk V U p.down (x p)) + barD'' V U (barMk V U p.down (x p)) ∈ _
  refine add_mem ?_ ?_
  · rw [barD'_barMk]
    exact barMk_mem V U (absModDifferential_mem V _ n _ hxp)
  · obtain ⟨_ | p⟩ := p
    · rw [barD''_barMk_zero]
      exact zero_mem _
    · rw [barD''_barMk_succ]
      exact barMk_mem V U (boundary_mem (barStages U p) V hxp)

/-! ### The contracting homotopy -/

/-- The map $\sigma^p\colon A\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U\to
A\otimes(\Sigma\widetilde A)^{\otimes(p+1)}\otimes U$, $a\otimes y\mapsto1\otimes\tilde a\otimes y$.
-/
noncomputable def stagesContraction (p : ℕ) :
    A.A ⊗[R] (barStages U p).M →ₗ[R] A.A ⊗[R] (barStages U (p + 1)).M :=
  TensorProduct.mk R A.A (barStages U (p + 1)).M 1 ∘ₗ TensorProduct.lift (stagesMk U p)

/-- **The contracting homotopy** `σ` of the bar construction ([Avr98, Construction 3.1.4]). -/
noncomputable def barContraction : Module.End R (BarCarrier (regularModule A) U) :=
  DirectSum.toModule R (ULift.{u} ℕ) _ fun p ↦
    barMk (regularModule A) U (p.down + 1) ∘ₗ stagesContraction U p.down

/-- **The augmentation** `π` of the bar construction, $a\otimes u\mapsto au$, zero on the summands
with $p>0$ ([Avr98, Construction 3.1.4]). -/
noncomputable def barAugmentation : BarCarrier (regularModule A) U →ₗ[R] (barStages U 0).M :=
  DirectSum.toModule R (ULift.{u} ℕ) _ fun
    | ⟨0⟩ => TensorProduct.lift (Algebra.lsmul R R (barStages U 0).M).toLinearMap
    | ⟨_ + 1⟩ => 0

/-- **The unit** `ι` of the bar construction, $u\mapsto1\otimes u$
([Avr98, Construction 3.1.4]). -/
noncomputable def barUnit : (barStages U 0).M →ₗ[R] BarCarrier (regularModule A) U :=
  barMk (regularModule A) U 0 ∘ₗ TensorProduct.mk R A.A (barStages U 0).M 1

/-- The unit `ι` maps `u` to $1\otimes u$. -/
theorem barUnit_apply (u : (barStages U 0).M) :
    barUnit U u = barMk (regularModule A) U 0 ((1 : A.A) ⊗ₜ u) :=
  rfl

/-- The homotopy $\sigma$ of the bar construction $B(A,U)$ sends $a\otimes y$ in the `p`-th summand
to $1\otimes\tilde a\otimes y$ in the summand of index `p + 1`. -/
theorem barContraction_barMk (p : ℕ) (a : A.A) (y : (barStages U p).M) :
    barContraction U (barMk (regularModule A) U p (a ⊗ₜ y)) =
      barMk (regularModule A) U (p + 1) ((1 : A.A) ⊗ₜ stagesMk U p a y) :=
  DirectSum.toModule_lof R (⟨p⟩ : ULift.{u} ℕ) _

/-- The augmentation $\pi\colon B(A,U)\to U$ sends $a\otimes u$ in the summand $A\otimes U$ to
`au`. -/
theorem barAugmentation_barMk_zero (a : A.A) (y : (barStages U 0).M) :
    barAugmentation U (barMk (regularModule A) U 0 (a ⊗ₜ y)) = a • y :=
  DirectSum.toModule_lof R (⟨0⟩ : ULift.{u} ℕ) _

/-- The augmentation $\pi\colon B(A,U)\to U$ is zero on the summands
$A\otimes(\Sigma\widetilde A)^{\otimes(p+1)}\otimes U$. -/
theorem barAugmentation_barMk_succ (p : ℕ) (x : A.A ⊗[R] (barStages U (p + 1)).M) :
    barAugmentation U (barMk (regularModule A) U (p + 1) x) = 0 :=
  DirectSum.toModule_lof R (⟨p + 1⟩ : ULift.{u} ℕ) _

variable {U} in
/-- An equality of linear maps on the bar construction $B(A,U)$ is checked on the elements
$a\otimes y$ of the summands. -/
theorem barCarrier_regular_ext {N : Type*} [AddCommGroup N] [Module R N]
    {f g : BarCarrier (regularModule A) U →ₗ[R] N}
    (h : ∀ p (a : A.A) y, f (barMk (regularModule A) U p (a ⊗ₜ y)) =
      g (barMk (regularModule A) U p (a ⊗ₜ y))) : f = g :=
  barCarrier_ext fun p x ↦ LinearMap.congr_fun
    (f := f ∘ₗ barMk (regularModule A) U p) (g := g ∘ₗ barMk (regularModule A) U p)
    (TensorProduct.ext' fun a y ↦ h p a y) x

/-- The tensor differential of $A\otimes_RY$ sends $a\otimes y$ to
$\partial a\otimes y+(-1)^{|a|}a\otimes\partial y$. -/
theorem tensorD_regular_tmul (a : A.A) (y : Y.M) :
    tensorD Y (regularModule A) (a ⊗ₜ y) = A.d a ⊗ₜ[R] y + koszulSign A a ⊗ₜ[R] Y.d y :=
  rfl

/-- For `y` in $(\Sigma\widetilde A)^{\otimes p}\otimes U$, the boundary $A\otimes(\Sigma\widetilde
A)^{\otimes(p+1)}\otimes U\to A\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$ sends
$a\otimes\tilde b\otimes y$ to $(-1)^{|a|}(ab\otimes y-a\otimes by)$. -/
theorem stagesBoundary_regular_tmul (p : ℕ) (a b : A.A) (y : (barStages U p).M) :
    stagesBoundary (regularModule A) U p (a ⊗ₜ stagesMk U p b y) =
      (koszulSign A a * b) ⊗ₜ[R] y - koszulSign A a ⊗ₜ[R] (b • y) :=
  rfl

/-- The composite $\sigma^{p}\delta^{p+1}$ maps $a\otimes w$ to $1\otimes aw$. -/
theorem stagesContraction_stagesBoundary (p : ℕ) (a : A.A) (w : (barStages U (p + 1)).M) :
    stagesContraction U p (stagesBoundary (regularModule A) U p (a ⊗ₜ w)) =
      (1 : A.A) ⊗ₜ (a • w) := by
  refine LinearMap.congr_fun (f := stagesContraction U p ∘ₗ stagesBoundary (regularModule A) U p ∘ₗ
    TensorProduct.mk R A.A (barStages U (p + 1)).M a) (g := TensorProduct.mk R A.A _ 1 ∘ₗ
      Algebra.lsmul R R (barStages U (p + 1)).M a) (stages_ext fun b y ↦ ?_) w
  have h := smul_stagesMk U p a b y
  refine (congrArg (stagesContraction U p) (stagesBoundary_regular_tmul U p a b y)).trans ?_
  rw [map_sub]
  exact (TensorProduct.tmul_sub _ _ _).symm.trans (congrArg ((1 : A.A) ⊗ₜ[R] ·) h.symm)

/-- The contraction of the second part of the differential of `a ⊗ y`. -/
private theorem barContraction_barD''_barMk (p : ℕ) (a : A.A) (y : (barStages U p).M) :
    barContraction U (barD'' (regularModule A) U (barMk (regularModule A) U p (a ⊗ₜ y))) =
      barMk (regularModule A) U p ((1 : A.A) ⊗ₜ (a • y)) -
        barUnit U (barAugmentation U (barMk (regularModule A) U p (a ⊗ₜ y))) := by
  rcases p with _ | p
  · rw [barD''_barMk_zero, map_zero, barAugmentation_barMk_zero]
    exact (sub_self _).symm
  · rw [barD''_barMk_succ, barAugmentation_barMk_succ, map_zero, sub_zero]
    refine Eq.trans ?_ (congrArg (barMk (regularModule A) U (p + 1))
      (stagesContraction_stagesBoundary U p a y))
    exact DirectSum.toModule_lof R (⟨p⟩ : ULift.{u} ℕ) _

/-- "$\partial\sigma+\sigma\partial=\operatorname{id}-\iota\pi$" ([Avr98, Construction 3.1.4]). -/
theorem barD_barContraction (x : BarCarrier (regularModule A) U) :
    barD (regularModule A) U (barContraction U x) + barContraction U (barD (regularModule A) U x) =
      x - barUnit U (barAugmentation U x) := by
  refine LinearMap.congr_fun (f := barD (regularModule A) U ∘ₗ barContraction U +
    barContraction U ∘ₗ barD (regularModule A) U)
    (g := LinearMap.id - barUnit U ∘ₗ barAugmentation U) (barCarrier_regular_ext fun p a y ↦ ?_) x
  have h1 : tensorD (barStages U (p + 1)) (regularModule A)
      ((1 : A.A) ⊗ₜ stagesMk U p a y) =
      -((1 : A.A) ⊗ₜ[R] stagesMk U p (A.d a) y) -
        (1 : A.A) ⊗ₜ[R] stagesMk U p (koszulSign A a) ((barStages U p).d y) := by
    have hd := stages_d_stagesMk U p a y
    refine (tensorD_regular_tmul (barStages U (p + 1)) 1 _).trans ?_
    rw [d_one, TensorProduct.zero_tmul, zero_add, koszulSign_one]
    refine (congrArg ((1 : A.A) ⊗ₜ[R] ·) hd).trans ?_
    exact (TensorProduct.tmul_sub _ _ _).trans (congrArg (· - _) (TensorProduct.tmul_neg _ _))
  have h2 : stagesBoundary (regularModule A) U p ((1 : A.A) ⊗ₜ stagesMk U p a y) =
      a ⊗ₜ y - (1 : A.A) ⊗ₜ (a • y) := by
    refine (stagesBoundary_regular_tmul U p 1 a y).trans ?_
    rw [koszulSign_one, one_mul]
  have h3 : barContraction U (barD' (regularModule A) U (barMk (regularModule A) U p (a ⊗ₜ y))) =
      barMk (regularModule A) U (p + 1) ((1 : A.A) ⊗ₜ stagesMk U p (A.d a) y) +
        barMk (regularModule A) U (p + 1)
          ((1 : A.A) ⊗ₜ stagesMk U p (koszulSign A a) ((barStages U p).d y)) := by
    rw [barD'_barMk]
    refine (congrArg (fun z ↦ barContraction U (barMk (regularModule A) U p z))
      (tensorD_regular_tmul (barStages U p) a y)).trans ?_
    rw [map_add, map_add, barContraction_barMk, barContraction_barMk]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    barD, map_add]
  rw [barContraction_barMk, barD'_barMk, barD''_barMk_succ, h1, h2, h3,
    barContraction_barD''_barMk, map_sub, map_sub, map_neg]
  abel

/-- "$\pi\iota=1_U$" ([Avr98, Construction 3.1.4]). -/
theorem barAugmentation_barUnit (u : (barStages U 0).M) :
    barAugmentation U (barUnit U u) = u :=
  (barAugmentation_barMk_zero U 1 u).trans (one_smul _ u)

/-- The augmentation `π` commutes with the differentials. -/
theorem barAugmentation_barD (x : BarCarrier (regularModule A) U) :
    barAugmentation U (barD (regularModule A) U x) = (barStages U 0).d (barAugmentation U x) := by
  refine LinearMap.congr_fun (f := barAugmentation U ∘ₗ barD (regularModule A) U)
    (g := (barStages U 0).d ∘ₗ barAugmentation U) (barCarrier_regular_ext fun p a y ↦ ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, barD_barMk, map_add]
  rcases p with _ | _ | p
  · rw [barD''_barMk_zero, map_zero, add_zero, barAugmentation_barMk_zero, d_smul_eq_koszulSign]
    refine (congrArg (fun z ↦ barAugmentation U (barMk (regularModule A) U 0 z))
      (tensorD_regular_tmul (barStages U 0) a y)).trans ?_
    rw [map_add, map_add, barAugmentation_barMk_zero, barAugmentation_barMk_zero]
  · rw [barD''_barMk_succ, barAugmentation_barMk_succ, barAugmentation_barMk_succ, map_zero,
      zero_add]
    refine LinearMap.congr_fun (f := barAugmentation U ∘ₗ barMk (regularModule A) U 0 ∘ₗ
      stagesBoundary (regularModule A) U 0 ∘ₗ TensorProduct.mk R A.A (barStages U (0 + 1)).M a)
      (g := 0) (stages_ext fun b u ↦ ?_) y
    refine (congrArg (fun z ↦ barAugmentation U (barMk (regularModule A) U 0 z))
      (stagesBoundary_regular_tmul U 0 a b u)).trans ?_
    rw [map_sub, map_sub, barAugmentation_barMk_zero, barAugmentation_barMk_zero, mul_smul,
      sub_self]
    rfl
  · rw [barD''_barMk_succ, barAugmentation_barMk_succ, barAugmentation_barMk_succ,
      barAugmentation_barMk_succ, map_zero, zero_add]

/-- The bar construction is graded by the total degree. -/
@[reducible]
noncomputable def barDecomposition : Decomposition (barGrading V U) :=
  directSumDecomposition (barSummand V U)

/-- The left action of `A` on the first factor of the bar construction. -/
theorem smul_barMk (p : ℕ) (a : A.A) (x : A.A ⊗[R] (barStages U p).M) :
    a • barMk (regularModule A) U p x = barMk (regularModule A) U p (a • x) :=
  ((DirectSum.lof A.A (ULift.{u} ℕ) (fun p ↦ A.A ⊗[R] (barStages U p.down).M) ⟨p⟩).map_smul
    a x).symm

private theorem barD''_barMk_mul_tmul (p : ℕ) (a b : A.A) (y : (barStages U p).M) :
    barD'' (regularModule A) U (barMk (regularModule A) U p ((a * b) ⊗ₜ y)) =
      koszulSign A a • barD'' (regularModule A) U (barMk (regularModule A) U p (b ⊗ₜ y)) := by
  rcases p with _ | p
  · rw [barD''_barMk_zero, barD''_barMk_zero, smul_zero]
  · rw [barD''_barMk_succ, barD''_barMk_succ, smul_barMk]
    congr 1
    refine LinearMap.congr_fun (f := stagesBoundary (regularModule A) U p ∘ₗ
      TensorProduct.mk R A.A (barStages U (p + 1)).M (a * b))
      (g := Algebra.lsmul R R (A.A ⊗[R] (barStages U p).M) (koszulSign A a) ∘ₗ
        stagesBoundary (regularModule A) U p ∘ₗ TensorProduct.mk R A.A (barStages U (p + 1)).M b)
      (stages_ext fun c z ↦ ?_) y
    refine (stagesBoundary_regular_tmul U p (a * b) c z).trans ?_
    refine Eq.trans ?_ (congrArg (koszulSign A a • ·) (stagesBoundary_regular_tmul U p b c z)).symm
    rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', koszulSign_mul, smul_eq_mul,
      smul_eq_mul, mul_assoc]

/-- The Leibniz rule for the bar construction. -/
theorem barD_smul (a : A.A) (x : BarCarrier (regularModule A) U) :
    barD (regularModule A) U (a • x) =
      A.d a • x + koszulSign A a • barD (regularModule A) U x := by
  refine LinearMap.congr_fun
    (f := barD (regularModule A) U ∘ₗ Algebra.lsmul R R (BarCarrier (regularModule A) U) a)
    (g := Algebra.lsmul R R (BarCarrier (regularModule A) U) (A.d a) +
      Algebra.lsmul R R (BarCarrier (regularModule A) U) (koszulSign A a) ∘ₗ
        barD (regularModule A) U)
    (barCarrier_regular_ext fun p b y ↦ ?_) x
  have h1 : tensorD (barStages U p) (regularModule A) ((a * b) ⊗ₜ y) =
      A.d a • (b ⊗ₜ[R] y) +
        koszulSign A a • tensorD (barStages U p) (regularModule A) (b ⊗ₜ y) := by
    rw [tensorD_regular_tmul, tensorD_regular_tmul, d_mul_eq_koszulSign, koszulSign_mul, smul_add,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
      smul_eq_mul, smul_eq_mul, TensorProduct.add_tmul, add_assoc]
  have h3 : a • barMk (regularModule A) U p (b ⊗ₜ y) = barMk (regularModule A) U p ((a * b) ⊗ₜ y) :=
    (smul_barMk U p a _).trans (congrArg _ (TensorProduct.smul_tmul' a b y))
  refine (congrArg (barD (regularModule A) U) h3).trans ?_
  rw [barD_barMk, h1, barD''_barMk_mul_tmul, map_add]
  have h4 := congrArg (koszulSign A a • ·) (barD_barMk (regularModule A) U p (b ⊗ₜ y))
  refine (add_assoc _ _ _).trans (congrArg₂ (· + ·) (smul_barMk U p _ _).symm ?_)
  exact (congrArg (· + _) (smul_barMk U p _ _).symm).trans ((smul_add _ _ _).symm.trans h4.symm)

/-- The action of `A` on the bar construction $B(A,U)$ is graded: the product of an element of `A`
of degree `m` and an element of degree `n` has degree $m+n$. -/
theorem smul_mem_barGrading {m n : ℤ} {a : A.A} (ha : a ∈ A.grading m)
    {x : BarCarrier (regularModule A) U} (hx : x ∈ barGrading (regularModule A) U n) :
    a • x ∈ barGrading (regularModule A) U (m + n) := fun p ↦ by
  have hxp : x p ∈ absModGrading (regularModule A) (barStages U p.down).toBase n := hx p
  change a • x p ∈ absModGrading (regularModule A) (barStages U p.down).toBase (m + n)
  generalize x p = z at hxp
  induction hxp using Submodule.span_induction with
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ r hx
  | mem x hx =>
    obtain ⟨i, j, b, y, hb, hy, rfl, rfl⟩ := hx
    exact Submodule.subset_span ⟨m + i, j, a * b, y, SetLike.mul_mem_graded ha hb, hy, by ring,
      TensorProduct.smul_tmul' a b y⟩

/-- **The bar construction** $B(A,U)$ ([Avr98, Construction 3.1.4]), a left differential graded
`A`-module. -/
noncomputable def bar : LeftModule A :=
  letI := barDecomposition (regularModule A) U
  { M := BarCarrier (regularModule A) U
    grading := barGrading (regularModule A) U
    smul_mem := fun _ _ _ _ ha hx ↦ smul_mem_barGrading U ha hx
    d := barD (regularModule A) U
    d_comp_d := LinearMap.ext (barD_barD (regularModule A) U)
    d_mem := fun _ _ hx ↦ barD_mem (regularModule A) U hx
    leibniz := fun m n a x ha _ ↦ by
      rw [barD_smul, koszulSign_of_mem ha, smul_assoc] }

end DifferentialGraded.LeftModule
