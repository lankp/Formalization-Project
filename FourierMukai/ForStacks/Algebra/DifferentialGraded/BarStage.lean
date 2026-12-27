/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.Algebra.DifferentialGraded.LeftModule
public import StacksFrontier.Algebra.DifferentialGraded.Module.AbsoluteTensorModule
public import StacksFrontier.Algebra.DifferentialGraded.Module.DegreeZeroAlgebra

/-!
# The module $\Sigma\widetilde A\otimes Y$

Let `A` be a differential graded algebra over a commutative ring `R`, let
$\widetilde A=\operatorname{Coker}(R\to A)$ and let `Y` be a left differential graded `A`-module.
Then $\Sigma\widetilde A\otimes_RY$, with the tensor differential, is a left differential graded
`A`-module with the action
$$a\cdot(\tilde a'\otimes y)=(-1)^{|a|}\bigl(\widetilde{aa'}\otimes y-\tilde a\otimes a'y\bigr).$$
It is the kernel of the multiplication $A\otimes_RY\to Y$, shifted by one, by
$\tilde a'\otimes y\mapsto a'\otimes y-1\otimes a'y$.  The iterates
$\Sigma\widetilde A\otimes\dots\otimes\Sigma\widetilde A\otimes U$ are the coefficients of the bar
construction of [Avr98, Construction 3.1.4].

## Main definitions

* `DifferentialGradedModule.ofComplex`: a graded module with a differential of square zero, as a
  differential graded module over the ground ring.
* `DifferentialGradedAlgebra.signMap`: the automorphism $a\mapsto(-1)^{|a|}a$.
* `DifferentialGradedAlgebra.unitCokernel`: the complex $\widetilde A$.
* `DifferentialGraded.LeftModule.barStage`: the left module $\Sigma\widetilde A\otimes_RY$.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Construction 3.1.4.

## Tags

bar construction, differential graded module
-/

@[expose] public section

universe u

open DirectSum
open scoped TensorProduct

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]

/-- A graded `R`-module with a differential of degree one and square zero, as a differential graded
module over the ground ring `R` in degree zero.  An abbreviation, so that its elements are those of
the given module, with the operations found for that. -/
noncomputable abbrev ofComplex {M : Type u} [AddCommGroup M] [Module R M] (ℳ : ℤ → Submodule R M)
    [Decomposition ℳ] (d : M →ₗ[R] M) (hdd : d ∘ₗ d = 0) (hd : ∀ n, ∀ x ∈ ℳ n, d x ∈ ℳ (n + 1)) :
    DifferentialGradedModule.{u, u, u} (DifferentialGradedAlgebra.degreeZero R R) :=
  letI : Module (MulOpposite R) M := Module.compHom M ((RingHom.id R).fromOpposite mul_comm)
  haveI : IsScalarTower R (MulOpposite R) M := ⟨fun r s x ↦ mul_smul r s.unop x⟩
  { M := M
    grading := ℳ
    smul_mem := fun n m x r hx hr ↦ by
      change r • x ∈ ℳ (n + m)
      by_cases hm : m = 0
      · rw [hm, add_zero]
        exact Submodule.smul_mem _ r hx
      · replace hr : r ∈ DifferentialGradedAlgebra.degreeZeroGrading R R m := hr
        rw [DifferentialGradedAlgebra.degreeZeroGrading_eq_bot R R hm, Submodule.mem_bot] at hr
        rw [hr, zero_smul]
        exact zero_mem _
    d := d
    d_comp_d := hdd
    d_mem := hd
    leibniz := fun n m x r _ _ ↦ by
      change d (r • x) = r • d x + (n.negOnePow : ℤ) • ((0 : R) • x)
      rw [map_smul, zero_smul, smul_zero, add_zero] }

end DifferentialGradedModule

namespace DifferentialGradedAlgebra

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra.{u, u} R)

/-- The automorphism $a\mapsto(-1)^{|a|}a$ of a differential graded algebra, as a linear map. -/
noncomputable def signMap : A.A →ₗ[R] A.A :=
  DirectSum.toModule R ℤ A.A (fun p ↦ (p.negOnePow : ℤ) • (A.grading p).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv A.grading).toLinearMap

variable {A}

/-- On the elements of degree `p` of a differential graded algebra, the sign map
$a\mapsto(-1)^{|a|}a$ is the multiplication by $(-1)^p$. -/
theorem signMap_of_mem {p : ℤ} {a : A.A} (ha : a ∈ A.grading p) :
    signMap A a = (p.negOnePow : ℤ) • a := by
  rw [signMap, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem _ ha]
  exact DirectSum.toModule_lof R p _

/-- The sign map $a\mapsto(-1)^{|a|}a$ of a differential graded algebra fixes the unit. -/
@[simp]
theorem signMap_one : signMap A 1 = 1 := by
  rw [signMap_of_mem SetLike.GradedOne.one_mem]
  simp

/-- The sign map $a\mapsto(-1)^{|a|}a$ of a differential graded algebra is multiplicative. -/
theorem signMap_mul (a b : A.A) : signMap A (a * b) = signMap A a * signMap A b := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, add_mul]
  | @homogeneous p a =>
    induction b using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp
    | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add, mul_add]
    | @homogeneous q b =>
      rw [signMap_of_mem (SetLike.mul_mem_graded a.2 b.2), signMap_of_mem a.2, signMap_of_mem b.2,
        smul_mul_smul_comm, Int.negOnePow_add, Units.val_mul]

/-- The sign map $a\mapsto(-1)^{|a|}a$ of a differential graded algebra is an involution. -/
@[simp]
theorem signMap_signMap (a : A.A) : signMap A (signMap A a) = a := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a a' ha ha' => rw [map_add, map_add, ha, ha']
  | @homogeneous p a =>
    rw [signMap_of_mem a.2, map_zsmul, signMap_of_mem a.2, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]

/-- The sign map $a\mapsto(-1)^{|a|}a$ of a differential graded algebra anticommutes with the
differential. -/
theorem signMap_d (a : A.A) : signMap A (A.d a) = -A.d (signMap A a) := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a a' ha ha' => rw [map_add, map_add, ha, ha', map_add, map_add, neg_add]
  | @homogeneous p a =>
    rw [signMap_of_mem a.2, signMap_of_mem (A.d_mem p a a.2), map_zsmul, Int.negOnePow_succ,
      Units.val_neg, neg_smul]

/-- The Leibniz rule $d(ab)=da\,b+(-1)^{|a|}a\,db$. -/
theorem d_mul_eq_signMap (a b : A.A) : A.d (a * b) = A.d a * b + signMap A a * A.d b := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']; abel
  | @homogeneous p a =>
    induction b using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp
    | add b b' hb hb' => simp only [mul_add, map_add, hb, hb']; abel
    | @homogeneous q b => rw [A.leibniz p q a b a.2 b.2, signMap_of_mem a.2, smul_mul_assoc]

variable (A) in
/-- The image of the ground ring in a differential graded algebra. -/
def unitRange : Submodule R A.A :=
  LinearMap.range (Algebra.linearMap R A.A)

/-- An element of a differential graded `R`-algebra `A` belongs to the image of `R` if and only if
it is a multiple $r\cdot1$ of the unit. -/
theorem mem_unitRange_iff {a : A.A} : a ∈ unitRange A ↔ ∃ r : R, r • (1 : A.A) = a := by
  simp only [unitRange, LinearMap.mem_range, Algebra.linearMap_apply,
    Algebra.algebraMap_eq_smul_one]

/-- The homogeneous components of an element of the image of `R` in a differential graded
`R`-algebra `A` belong to this image. -/
theorem decompose_mem_unitRange (i : ℤ) (a : A.A) (ha : a ∈ unitRange A) :
    (decompose A.grading a i : A.A) ∈ unitRange A := by
  obtain ⟨r, rfl⟩ := mem_unitRange_iff.1 ha
  have h : r • (1 : A.A) ∈ A.grading 0 := Submodule.smul_mem _ r SetLike.GradedOne.one_mem
  by_cases hi : 0 = i
  · subst hi
    rwa [decompose_of_mem_same _ h]
  · rw [decompose_of_mem_ne _ h hi]
    exact zero_mem _

/-- The differential of a differential graded `R`-algebra `A` vanishes on the image of `R`. -/
theorem unitRange_le_ker_d : unitRange A ≤ LinearMap.ker A.d := fun a ha ↦ by
  obtain ⟨r, rfl⟩ := mem_unitRange_iff.1 ha
  rw [LinearMap.mem_ker, map_smul, d_one, smul_zero]

variable (A) in
/-- The complex $\widetilde A=\operatorname{Coker}(R\to A)$ of [Avr98, Construction 3.1.4].  An
abbreviation, so that its elements are those of the quotient `A.A ⧸ unitRange A`. -/
noncomputable abbrev unitCokernel :
    DifferentialGradedModule.{u, u, u} (DifferentialGradedAlgebra.degreeZero R R) :=
  letI : Decomposition (Submodule.quotientGrading A.grading (unitRange A)) :=
    Submodule.quotientGrading.decomposition A.grading (unitRange A) decompose_mem_unitRange
  DifferentialGradedModule.ofComplex (Submodule.quotientGrading A.grading (unitRange A))
    ((unitRange A).mapQ (unitRange A) A.d (unitRange_le_ker_d.trans fun a ha ↦ by
      rw [Submodule.mem_comap, LinearMap.mem_ker.1 ha]; exact zero_mem _))
    (Submodule.linearMap_qext _ (LinearMap.ext fun a ↦
      congrArg (Submodule.Quotient.mk (p := unitRange A)) (LinearMap.congr_fun A.d_comp_d a)))
    fun n x hx ↦ by
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨A.d a, A.d_mem n a ha, rfl⟩

end DifferentialGradedAlgebra

namespace DifferentialGraded.LeftModule

open DifferentialGradedAlgebra DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, u} R} (Y : LeftModule A)

/-- The Leibniz rule $d(ay)=da\,y+(-1)^{|a|}a\,dy$. -/
theorem d_smul_eq_signMap (a : A.A) (y : Y.M) :
    Y.d (a • y) = A.d a • y + signMap A a • Y.d y := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a a' ha ha' => simp only [add_smul, map_add, ha, ha']; abel
  | @homogeneous p a =>
    induction y using DirectSum.Decomposition.inductionOn Y.grading with
    | zero => simp
    | add y y' hy hy' => simp only [smul_add, map_add, hy, hy']; abel
    | @homogeneous q y => rw [Y.leibniz p q a y a.2 y.2, signMap_of_mem a.2, smul_assoc]

/-- The complex underlying a left differential graded module.  An abbreviation, so that its elements
are those of the module, with the operations found for that. -/
noncomputable abbrev toBase : DifferentialGradedModule.{u, u, u} (degreeZero R R) :=
  ofComplex Y.grading Y.d Y.d_comp_d Y.d_mem

variable (A) in
/-- The class in $\widetilde A$ of an element of `A`. -/
noncomputable def toUnitCokernel : A.A →ₗ[R] A.A ⧸ unitRange A :=
  (unitRange A).mkQ

/-- The multiples of the unit vanish in $\widetilde A$. -/
theorem toUnitCokernel_smul_one (r : R) : toUnitCokernel A (r • 1) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (mem_unitRange_iff.2 ⟨r, rfl⟩)

section Boundary

variable (V : DifferentialGradedModule.{u, u, u} A)

/-- The linear map $a\mapsto(v\otimes y\mapsto va\otimes y-v\otimes ay)$ from `A` to the
endomorphisms of $V\otimes_RY$. -/
noncomputable def balancingMap : A.A →ₗ[R] Module.End R (V.M ⊗[R] Y.M) :=
  LinearMap.rTensorHom Y.M ∘ₗ (Algebra.lsmul R R V.M).toLinearMap ∘ₗ
      (MulOpposite.opLinearEquiv R).toLinearMap -
    LinearMap.lTensorHom V.M ∘ₗ (Algebra.lsmul R R Y.M).toLinearMap

/-- The endomorphism of $V\otimes_RY$ given by an element `a` of `A` sends $v\otimes y$ to
$va\otimes y-v\otimes ay$. -/
theorem balancingMap_tmul (a : A.A) (v : V.M) (y : Y.M) :
    balancingMap Y V a (v ⊗ₜ y) = (MulOpposite.op a • v) ⊗ₜ[R] y - v ⊗ₜ[R] (a • y) :=
  rfl

/-- The endomorphism $v\otimes y\mapsto va\otimes y-v\otimes ay$ of $V\otimes_RY$ is zero for `a` in
the image of `R`. -/
theorem unitRange_le_ker_balancingMap : unitRange A ≤ LinearMap.ker (balancingMap Y V) :=
  fun a ha ↦ by
    obtain ⟨r, rfl⟩ := mem_unitRange_iff.1 ha
    refine LinearMap.mem_ker.2 (TensorProduct.ext' fun v y ↦ ?_)
    rw [balancingMap_tmul, MulOpposite.op_smul, MulOpposite.op_one, smul_assoc, one_smul,
      smul_assoc, one_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', sub_self]
    rfl

/-- **The boundary** $V\otimes_R(\widetilde A\otimes_RY)\to V\otimes_RY$ of the bar construction,
$v\otimes\tilde a\otimes y\mapsto(-1)^{|v|}(va\otimes y-v\otimes ay)$. -/
noncomputable def barBoundary :
    V.M ⊗[R] ((A.A ⧸ unitRange A) ⊗[R] Y.M) →ₗ[R] V.M ⊗[R] Y.M :=
  TensorProduct.lift ((unitRange A).liftQ (balancingMap Y V) (unitRange_le_ker_balancingMap Y V)) ∘ₗ
    (TensorProduct.leftComm R V.M (A.A ⧸ unitRange A) Y.M).toLinearMap ∘ₗ
      (absKoszulSign V).rTensor _

/-- The boundary $V\otimes_R(\widetilde A\otimes_RY)\to V\otimes_RY$ sends
$v\otimes\tilde a\otimes y$ to $(-1)^{|v|}(va\otimes y-v\otimes ay)$. -/
theorem barBoundary_tmul (v : V.M) (a : A.A) (y : Y.M) :
    barBoundary Y V (v ⊗ₜ (toUnitCokernel A a ⊗ₜ y)) =
      (MulOpposite.op a • absKoszulSign V v) ⊗ₜ[R] y - absKoszulSign V v ⊗ₜ[R] (a • y) :=
  rfl

end Boundary

/-- The action of `a` on $\widetilde A\otimes_RY$: the map
$\tilde a'\otimes y\mapsto(-1)^{|a|}(\widetilde{aa'}\otimes y-\tilde a\otimes a'y)$. -/
noncomputable def barStageAct : A.A →ₗ[R] Module.End R ((A.A ⧸ unitRange A) ⊗[R] Y.M) :=
  (TensorProduct.mk R A.A _).compr₂
    ((toUnitCokernel A).rTensor Y.M ∘ₗ barBoundary Y (regularModule A))

/-- The sign map of `A` as a right differential graded module over itself is the sign map
$a\mapsto(-1)^{|a|}a$ of the algebra `A`. -/
theorem absKoszulSign_regularModule (a : A.A) :
    absKoszulSign (regularModule A) a = signMap A a :=
  rfl

/-- The action of `a` on $\widetilde A\otimes_RY$ sends $\tilde a'\otimes y$ to
$(-1)^{|a|}(\widetilde{aa'}\otimes y-\tilde a\otimes a'y)$. -/
theorem barStageAct_tmul (a a' : A.A) (y : Y.M) :
    barStageAct Y a (toUnitCokernel A a' ⊗ₜ y) =
      toUnitCokernel A (signMap A a * a') ⊗ₜ[R] y - toUnitCokernel A (signMap A a) ⊗ₜ[R] (a' • y) :=
  (congrArg ((toUnitCokernel A).rTensor Y.M) (barBoundary_tmul Y (regularModule A) a a' y)).trans
    (map_sub _ _ _)

/-- An equality of linear maps on $\widetilde A\otimes_RY$ is checked on the elements
$\tilde a\otimes y$. -/
theorem unitCokernel_tensor_ext {N : Type*} [AddCommGroup N] [Module R N]
    {f g : (A.A ⧸ unitRange A) ⊗[R] Y.M →ₗ[R] N}
    (h : ∀ a y, f (toUnitCokernel A a ⊗ₜ y) = g (toUnitCokernel A a ⊗ₜ y)) : f = g :=
  TensorProduct.ext' fun x y ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
    exact h a y

/-- The unit of `A` acts on $\widetilde A\otimes_RY$ as the identity. -/
theorem barStageAct_one : barStageAct Y 1 = LinearMap.id :=
  unitCokernel_tensor_ext Y fun a y ↦ by
    have h : toUnitCokernel A 1 = 0 := by simpa using toUnitCokernel_smul_one (A := A) (1 : R)
    rw [barStageAct_tmul, signMap_one, one_mul, h, TensorProduct.zero_tmul, sub_zero,
      LinearMap.id_apply]

/-- The action of a product `ab` on $\widetilde A\otimes_RY$ is the composite of the actions of `b`
and `a`. -/
theorem barStageAct_mul (a b : A.A) :
    barStageAct Y (a * b) = barStageAct Y a ∘ₗ barStageAct Y b :=
  unitCokernel_tensor_ext Y fun c y ↦ by
    simp only [LinearMap.comp_apply, barStageAct_tmul, map_sub, signMap_mul, mul_assoc, mul_smul]
    abel

/-- The left action of `A` on $\Sigma\widetilde A\otimes_RY$.  An abbreviation, so that it unfolds
when it is declared as an instance. -/
noncomputable abbrev barStageModule : Module A.A ((A.A ⧸ unitRange A) ⊗[R] Y.M) :=
  Module.compHom _ ({ toFun := barStageAct Y
                      map_one' := barStageAct_one Y
                      map_mul' := barStageAct_mul Y
                      map_zero' := map_zero _
                      map_add' := map_add _ } : A.A →+* Module.End R _)

/-- The complex $\Sigma\widetilde A\otimes_RY$.  An abbreviation, so that its elements are those of
the tensor product `(A.A ⧸ unitRange A) ⊗[R] Y.M`. -/
noncomputable abbrev barStageBase : DifferentialGradedModule.{u, u, u} (degreeZero R R) :=
  absoluteTensorModule ((unitCokernel A).shift 1) Y.toBase

/-- The differential of $\Sigma\widetilde A\otimes_RY$. -/
noncomputable def barStageD : Module.End R ((A.A ⧸ unitRange A) ⊗[R] Y.M) :=
  (barStageBase Y).d

/-- The differential of $\Sigma\widetilde A\otimes_RY$ maps $\tilde a\otimes y$ to
$-\widetilde{\partial a}\otimes y-(-1)^{|a|}\tilde a\otimes\partial y$. -/
theorem barStageBase_d_tmul (a : A.A) (y : Y.M) :
    barStageD Y (toUnitCokernel A a ⊗ₜ y) =
      -(toUnitCokernel A (A.d a) ⊗ₜ[R] y) - toUnitCokernel A (signMap A a) ⊗ₜ[R] Y.d y := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a a' ha ha' =>
    simp only [map_add, TensorProduct.add_tmul] at ha ha' ⊢
    rw [ha, ha']
    abel
  | @homogeneous p a =>
    have hmem : toUnitCokernel A a ∈ ((unitCokernel A).shift 1).grading (p - 1) := by
      rw [shift_grading, sub_add_cancel]
      exact ⟨a, a.2, rfl⟩
    refine (absModDifferential_tmul _ Y.toBase (p - 1) ⟨_, hmem⟩ y).trans ?_
    rw [signMap_of_mem a.2, map_zsmul, ← TensorProduct.smul_tmul', Int.negOnePow_sub,
      Int.negOnePow_one, mul_neg, mul_one, Units.val_neg, neg_smul, ← sub_eq_add_neg]
    congr 1
    refine Eq.trans ?_ (TensorProduct.neg_tmul _ _)
    congr 1
    exact (Units.smul_def _ _).trans (by simp; rfl)

/-- The action of `A` on $\Sigma\widetilde A\otimes_RY$ satisfies the Leibniz rule
$\partial(ax)=\partial(a)x+(-1)^{|a|}a\,\partial(x)$. -/
theorem barStageBase_d_act (a : A.A) (x : (A.A ⧸ unitRange A) ⊗[R] Y.M) :
    barStageD Y (barStageAct Y a x) =
      barStageAct Y (A.d a) x + barStageAct Y (signMap A a) (barStageD Y x) := by
  refine LinearMap.congr_fun (f := barStageD Y ∘ₗ barStageAct Y a)
    (g := barStageAct Y (A.d a) + barStageAct Y (signMap A a) ∘ₗ barStageD Y)
    (unitCokernel_tensor_ext Y fun b y ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearMap.add_apply]
  rw [barStageAct_tmul, map_sub, barStageBase_d_tmul, barStageBase_d_tmul, barStageBase_d_tmul,
    map_sub, map_neg, barStageAct_tmul, barStageAct_tmul, barStageAct_tmul]
  simp only [d_mul_eq_signMap, d_smul_eq_signMap, signMap_mul, signMap_signMap, signMap_d,
    map_add, map_neg, neg_mul, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.neg_tmul]
  abel

/-- The action of `A` on $\Sigma\widetilde A\otimes_RY$ is graded: an element of `A` of degree `m`
sends the elements of degree `n` to elements of degree $m+n$. -/
theorem barStageAct_mem {m n : ℤ} {a : A.A} (ha : a ∈ A.grading m)
    {x : (A.A ⧸ unitRange A) ⊗[R] Y.M} (hx : x ∈ (barStageBase Y).grading n) :
    barStageAct Y a x ∈ (barStageBase Y).grading (m + n) := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  | mem x hx =>
    obtain ⟨p, q, b, y, ⟨b, hb, rfl⟩, hy, rfl, rfl⟩ := hx
    replace hy : y ∈ Y.grading q := hy
    replace hb : b ∈ A.grading (p + 1) := hb
    have hsa : signMap A a ∈ A.grading m := by
      rw [signMap_of_mem ha]
      exact zsmul_mem ha _
    have key {p' q' : ℤ} (h : p' + q' = m + (p + q) + 1) {c : A.A} (hc : c ∈ A.grading p')
        {z : Y.M} (hz : z ∈ Y.grading q') :
        toUnitCokernel A c ⊗ₜ[R] z ∈ (barStageBase Y).grading (m + (p + q)) :=
      Submodule.subset_span ⟨p' - 1, q', _, z, by
        rw [shift_grading, sub_add_cancel]
        exact ⟨c, hc, rfl⟩, hz, by lia, rfl⟩
    refine (barStageAct_tmul Y a b y).symm ▸ sub_mem (key ?_ (SetLike.mul_mem_graded hsa hb) hy)
      (key ?_ hsa (Y.smul_mem _ _ b y hb hy)) <;> lia

/-- **The left differential graded module** $\Sigma\widetilde A\otimes_RY$, with the action
$a\cdot(\tilde a'\otimes y)=(-1)^{|a|}(\widetilde{aa'}\otimes y-\tilde a\otimes a'y)$. -/
noncomputable def barStage : LeftModule A :=
  letI := barStageModule Y
  { M := (A.A ⧸ unitRange A) ⊗[R] Y.M
    isScalarTower := ⟨fun r a x ↦ LinearMap.congr_fun ((barStageAct Y).map_smul r a) x⟩
    grading := (barStageBase Y).grading
    decomposition := (barStageBase Y).decomposition
    smul_mem := fun _ _ _ _ ha hx ↦ barStageAct_mem Y ha hx
    d := barStageD Y
    d_comp_d := (barStageBase Y).d_comp_d
    d_mem := (barStageBase Y).d_mem
    leibniz := fun m n a x ha _ ↦ by
      refine (barStageBase_d_act Y a x).trans ?_
      rw [signMap_of_mem ha, map_zsmul, LinearMap.smul_apply]
      rfl }

end DifferentialGraded.LeftModule
