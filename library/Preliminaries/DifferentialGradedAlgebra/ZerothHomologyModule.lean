/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DifferentialGradedAlgebra.CohomologicalRegrading
public import Preliminaries.DifferentialGradedAlgebra.Module.EvaluationAtOne
public import Preliminaries.DifferentialGradedAlgebra.Module.PropertyPGeneral

/-!
# The zeroth homology of a differential graded algebra as a DG module

Let `A` be an algebra graded by `ℕ` with a differential `∂` lowering degrees by one (AxiomMath's
`DividedPowers.TateResolution.IsDifferentialGradedAlgebra`), read as a differential graded
algebra by `DividedPowers.TateResolution.regradedDifferentialGradedAlgebra`. This file
constructs its zeroth homology $H_0(A)=A_0/\partial(A_1)$ as a DG module over `A`, concentrated
in degree zero, and the augmentation $A\to H_0(A)$, which is a quasi-isomorphism when `A` is
acyclic in positive degrees. For a resolution $A\langle X\rangle$ of `S` this is the DG module
`S` and the quasi-isomorphism $A\langle X\rangle\to S$ of [Avr98, §6.2].

## Main definitions

* `DividedPowers.TateResolution.zerothHomologyKernel`: the right ideal of the elements whose
  component of degree zero is a boundary.
* `DividedPowers.TateResolution.zerothHomologyModule`: the DG module $H_0(A)$.
* `DividedPowers.TateResolution.zerothHomologyMk`: the quotient map $A\to H_0(A)$, linear over
  the ground ring.
* `DividedPowers.TateResolution.zerothHomologyAugmentation`: the same map as a homomorphism of
  DG modules from `A` acting on itself.

## Main results

* `DividedPowers.TateResolution.zerothHomologyMk_eq_zero_iff_of_mem`: the kernel of the
  augmentation in degree zero is $\partial(A_1)$.
* `DividedPowers.TateResolution.op_smul_eq_zero_of_mem`,
  `DividedPowers.TateResolution.op_d_smul_eq_zero`: the elements of positive degree and the
  boundaries act by zero on $H_0(A)$.
* `DividedPowers.TateResolution.zerothHomologyAugmentation_surjective`,
  `DividedPowers.TateResolution.quasiIso_zerothHomologyAugmentation`: the augmentation is
  surjective, and a quasi-isomorphism when every cycle of positive degree is a boundary.

## Implementation notes

The underlying module is the quotient `A ⧸ zerothHomologyKernel 𝒜 d` of `A` by a right ideal,
so that the right action of `A` is the one of the quotient; the kernel is also a left ideal.
The grading is cohomological, as for every `DifferentialGradedModule`: the homological degree
`m` is the degree `-m`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, §6.2.

## Tags

differential graded algebra, homology, augmentation, quasi-isomorphism
-/

@[expose] public section

universe u w

open CategoryTheory DirectSum

namespace DividedPowers.TateResolution

variable {R : Type u} {A : Type w} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d]

/-! ### The boundaries of degree zero -/

/-- The product of a boundary of degree zero with an element of degree zero is a boundary:
$\partial(b)\,a=\partial(ba)$. -/
private theorem d_mul_mem_map_d {b a : A} (hb : b ∈ 𝒜 1) (ha : a ∈ 𝒜 0) :
    d b * a ∈ (𝒜 1).map d := by
  refine ⟨b * a, SetLike.mul_mem_graded hb ha, ?_⟩
  rw [IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) hb ha,
    IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) ha, mul_zero, smul_zero, add_zero]

/-- The product of an element of degree zero with a boundary of degree zero is a boundary:
$a\,\partial(b)=\partial(ab)$. -/
private theorem mul_d_mem_map_d {a b : A} (ha : a ∈ 𝒜 0) (hb : b ∈ 𝒜 1) :
    a * d b ∈ (𝒜 1).map d := by
  refine ⟨a * b, by simpa using SetLike.mul_mem_graded ha hb, ?_⟩
  rw [IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) ha hb,
    IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) ha, zero_mul, zero_add, pow_zero, one_smul]

/-- The component of degree zero of a boundary `∂a` is the boundary of the component of degree
one of `a`. -/
theorem decompose_d_zero (a : A) :
    (decompose 𝒜 (d a) 0 : A) = d (decompose 𝒜 a 1 : A) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i a =>
    rcases i with _ | _ | i
    · rw [IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := d) a.2,
        decompose_of_mem_ne 𝒜 a.2 zero_ne_one]
      simp
    · rw [decompose_of_mem_same 𝒜 (IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (d := d) a.2),
        decompose_of_mem_same 𝒜 a.2]
    · rw [decompose_of_mem_ne 𝒜 (IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (d := d) a.2)
        (Nat.succ_ne_zero i), decompose_of_mem_ne 𝒜 a.2 (by lia), map_zero]
  | add a a' ha ha' =>
    rw [map_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, ha, ha', decompose_add,
      DirectSum.add_apply, Submodule.coe_add, map_add]

/-- The kernel of the augmentation $A\to H_0(A)$ of a differential graded algebra graded by `ℕ`:
the elements whose component of degree zero is a boundary, a right ideal. -/
def zerothHomologyKernel : Submodule Aᵐᵒᵖ A where
  carrier := {x | (decompose 𝒜 x 0 : A) ∈ (𝒜 1).map d}
  add_mem' {x y} hx hy := by
    change (decompose 𝒜 (x + y) 0 : A) ∈ (𝒜 1).map d
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact add_mem hx hy
  zero_mem' := by
    change (decompose 𝒜 (0 : A) 0 : A) ∈ (𝒜 1).map d
    rw [decompose_zero]
    exact zero_mem _
  smul_mem' c x hx := by
    obtain ⟨b, hb, hbx⟩ := hx
    have h := (GradedRing.projZeroRingHom 𝒜).map_mul x c.unop
    rw [GradedRing.projZeroRingHom_apply, GradedRing.projZeroRingHom_apply,
      GradedRing.projZeroRingHom_apply] at h
    change (decompose 𝒜 (c • x) 0 : A) ∈ (𝒜 1).map d
    rw [MulOpposite.smul_eq_mul_unop, h, ← hbx]
    exact d_mul_mem_map_d 𝒜 d hb (SetLike.coe_mem _)

variable {𝒜 d}

/-- An element lies in the kernel of the augmentation when its component of degree zero is a
boundary. -/
theorem mem_zerothHomologyKernel {x : A} :
    x ∈ zerothHomologyKernel 𝒜 d ↔ ∃ b ∈ 𝒜 1, d b = (decompose 𝒜 x 0 : A) :=
  Iff.rfl

/-- The homogeneous elements of positive degree lie in the kernel of the augmentation. -/
theorem mem_zerothHomologyKernel_of_mem {m : ℕ} (hm : 0 < m) {a : A} (ha : a ∈ 𝒜 m) :
    a ∈ zerothHomologyKernel 𝒜 d :=
  mem_zerothHomologyKernel.2 ⟨0, zero_mem _, by
    rw [map_zero, decompose_of_mem_ne 𝒜 ha hm.ne']⟩

/-- An element of degree zero lies in the kernel of the augmentation exactly when it is a
boundary. -/
theorem mem_zerothHomologyKernel_iff_of_mem {a : A} (ha : a ∈ 𝒜 0) :
    a ∈ zerothHomologyKernel 𝒜 d ↔ ∃ b ∈ 𝒜 1, d b = a := by
  rw [mem_zerothHomologyKernel, decompose_of_mem_same 𝒜 ha]

/-- The boundaries lie in the kernel of the augmentation. -/
theorem d_mem_zerothHomologyKernel (a : A) : d a ∈ zerothHomologyKernel 𝒜 d :=
  mem_zerothHomologyKernel.2 ⟨_, SetLike.coe_mem _, (decompose_d_zero 𝒜 d a).symm⟩

/-- An element differs from its component of degree zero by an element of the kernel of the
augmentation. -/
theorem sub_decompose_zero_mem_zerothHomologyKernel (a : A) :
    a - (decompose 𝒜 a 0 : A) ∈ zerothHomologyKernel 𝒜 d :=
  mem_zerothHomologyKernel.2 ⟨0, zero_mem _, by
    rw [map_zero, decompose_sub, DirectSum.sub_apply, decompose_coe, of_eq_same, sub_self]
    rfl⟩

/-- The kernel of the augmentation is a left ideal. -/
theorem mul_mem_zerothHomologyKernel (a : A) {x : A} (hx : x ∈ zerothHomologyKernel 𝒜 d) :
    a * x ∈ zerothHomologyKernel 𝒜 d := by
  obtain ⟨b, hb, hbx⟩ := hx
  have h := (GradedRing.projZeroRingHom 𝒜).map_mul a x
  rw [GradedRing.projZeroRingHom_apply, GradedRing.projZeroRingHom_apply,
    GradedRing.projZeroRingHom_apply] at h
  change (decompose 𝒜 (a * x) 0 : A) ∈ (𝒜 1).map d
  rw [h, ← hbx]
  exact mul_d_mem_map_d 𝒜 d (SetLike.coe_mem _) hb

/-- The elements of nonzero cohomological degree lie in the kernel of the augmentation. -/
theorem mem_zerothHomologyKernel_of_mem_cohomologicalGrade {n : ℤ} (hn : n ≠ 0) {a : A}
    (ha : a ∈ cohomologicalGrade 𝒜 n) : a ∈ zerothHomologyKernel 𝒜 d := by
  by_cases h : n ≤ 0
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat h
    rw [cohomologicalGrade_neg_natCast] at ha
    exact mem_zerothHomologyKernel_of_mem (by lia) ha
  · rw [eq_zero_of_mem_cohomologicalGrade_of_pos 𝒜 (by lia) ha]
    exact zero_mem _

/-! ### The module `H_0(A)` -/

/-- The elements of nonzero cohomological degree act by zero on $H_0(A)$. -/
theorem op_smul_eq_zero_of_mem_cohomologicalGrade {n : ℤ} (hn : n ≠ 0) {a : A}
    (ha : a ∈ cohomologicalGrade 𝒜 n) (v : A ⧸ zerothHomologyKernel 𝒜 d) :
    MulOpposite.op a • v = 0 := by
  induction v using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, op_smul_eq_mul]
    exact mul_mem_zerothHomologyKernel x (mem_zerothHomologyKernel_of_mem_cohomologicalGrade hn ha)

/-- The boundaries act by zero on $H_0(A)$. -/
theorem op_d_smul_eq_zero (a : A) (v : A ⧸ zerothHomologyKernel 𝒜 d) :
    MulOpposite.op (d a) • v = 0 := by
  induction v using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, op_smul_eq_mul]
    exact mul_mem_zerothHomologyKernel x (d_mem_zerothHomologyKernel a)

/-- The homogeneous elements of positive degree act by zero on $H_0(A)$. -/
theorem op_smul_eq_zero_of_mem {m : ℕ} (hm : 0 < m) {a : A} (ha : a ∈ 𝒜 m)
    (v : A ⧸ zerothHomologyKernel 𝒜 d) : MulOpposite.op a • v = 0 :=
  op_smul_eq_zero_of_mem_cohomologicalGrade (n := -(m : ℤ)) (by lia)
    (by rwa [cohomologicalGrade_neg_natCast]) v

variable (𝒜 d)

/-- The grading of $H_0(A)$, concentrated in degree zero. -/
def zerothHomologyGrade (k : ℤ) : Submodule R (A ⧸ zerothHomologyKernel 𝒜 d) :=
  if k = 0 then ⊤ else ⊥

variable {𝒜 d}

/-- Every element of $H_0(A)$ has degree zero. -/
theorem mem_zerothHomologyGrade_zero (v : A ⧸ zerothHomologyKernel 𝒜 d) :
    v ∈ zerothHomologyGrade 𝒜 d 0 := by
  simp [zerothHomologyGrade]

/-- The pieces of nonzero degree of $H_0(A)$ vanish. -/
theorem eq_zero_of_mem_zerothHomologyGrade {k : ℤ} (hk : k ≠ 0)
    {v : A ⧸ zerothHomologyKernel 𝒜 d} (hv : v ∈ zerothHomologyGrade 𝒜 d k) : v = 0 := by
  simpa [zerothHomologyGrade, hk] using hv

variable (𝒜 d)

/-- The module $H_0(A)$ is the direct sum of its homogeneous pieces. -/
noncomputable instance instDecompositionZerothHomologyGrade :
    DirectSum.Decomposition (zerothHomologyGrade 𝒜 d) :=
  DirectSum.Decomposition.ofAddHom (zerothHomologyGrade 𝒜 d)
    ((DirectSum.of (fun k ↦ zerothHomologyGrade 𝒜 d k) 0).comp
      ((AddMonoidHom.id _).codRestrict (zerothHomologyGrade 𝒜 d 0) mem_zerothHomologyGrade_zero))
    (AddMonoidHom.ext fun v ↦ by simp)
    (DirectSum.addHom_ext fun k v ↦ by
      by_cases hk : k = 0
      · subst hk
        simp
      · obtain rfl : v = 0 := Subtype.ext (eq_zero_of_mem_zerothHomologyGrade hk v.2)
        rw [map_zero, map_zero, map_zero])

/-- **The zeroth homology of a differential graded algebra `A` graded by `ℕ`, as a DG module over
`A`**: the quotient $H_0(A)=A_0/\partial(A_1)$ of `A` by the elements whose component of degree
zero is a boundary, concentrated in degree zero, with zero differential and the right action
induced by the multiplication of `A`. -/
noncomputable def zerothHomologyModule :
    DifferentialGradedModule.{u, w, w} (regradedDifferentialGradedAlgebra 𝒜 d) where
  M := A ⧸ zerothHomologyKernel 𝒜 d
  rmodule := inferInstanceAs (Module Aᵐᵒᵖ (A ⧸ zerothHomologyKernel 𝒜 d))
  isScalarTower := inferInstanceAs (IsScalarTower R Aᵐᵒᵖ (A ⧸ zerothHomologyKernel 𝒜 d))
  grading := zerothHomologyGrade 𝒜 d
  smul_mem n m x a hx ha := by
    change (MulOpposite.op (α := A) a • x : A ⧸ zerothHomologyKernel 𝒜 d) ∈
      zerothHomologyGrade 𝒜 d (n + m)
    by_cases hnm : n + m = 0
    · rw [hnm]
      exact mem_zerothHomologyGrade_zero (𝒜 := 𝒜) (d := d) _
    · by_cases hn : n = 0
      · rw [op_smul_eq_zero_of_mem_cohomologicalGrade (𝒜 := 𝒜) (d := d) (by lia : m ≠ 0) ha]
        exact zero_mem _
      · rw [eq_zero_of_mem_zerothHomologyGrade hn hx, smul_zero]
        exact zero_mem _
  d := 0
  d_comp_d := LinearMap.zero_comp _
  d_mem _ _ _ := zero_mem _
  leibniz n _ x a _ _ := by
    have h : MulOpposite.op (d (show A from a)) • x = 0 := op_d_smul_eq_zero _ x
    change (0 : A ⧸ zerothHomologyKernel 𝒜 d) =
      MulOpposite.op (α := A) a • (0 : A ⧸ zerothHomologyKernel 𝒜 d) +
        (n.negOnePow : ℤ) • (MulOpposite.op (d (show A from a)) • x)
    rw [h, smul_zero, smul_zero, zero_add]

/-- The differential of $H_0(A)$ is zero. -/
@[simp]
theorem zerothHomologyModule_d : (zerothHomologyModule 𝒜 d).d = 0 :=
  rfl

/-- The grading of $H_0(A)$ is concentrated in degree zero. -/
theorem zerothHomologyModule_grading :
    (zerothHomologyModule 𝒜 d).grading = zerothHomologyGrade 𝒜 d :=
  rfl

/-! ### The augmentation -/

/-- The quotient map $A\to H_0(A)$, as a linear map over the ground ring. -/
noncomputable def zerothHomologyMk : A →ₗ[R] A ⧸ zerothHomologyKernel 𝒜 d :=
  (zerothHomologyKernel 𝒜 d).mkQ.restrictScalars R

variable {𝒜 d}

/-- The quotient map $A\to H_0(A)$ sends an element to its class. -/
theorem zerothHomologyMk_apply (a : A) : zerothHomologyMk 𝒜 d a = Submodule.Quotient.mk a :=
  rfl

/-- The quotient map $A\to H_0(A)$ is linear for the right action. -/
theorem zerothHomologyMk_mul (x a : A) :
    zerothHomologyMk 𝒜 d (x * a) = MulOpposite.op a • zerothHomologyMk 𝒜 d x :=
  rfl

/-- The quotient map $A\to H_0(A)$ is surjective. -/
theorem zerothHomologyMk_surjective : Function.Surjective (zerothHomologyMk 𝒜 d) :=
  Submodule.Quotient.mk_surjective _

/-- The quotient map $A\to H_0(A)$ vanishes exactly on the elements whose component of degree
zero is a boundary. -/
theorem zerothHomologyMk_eq_zero_iff {a : A} :
    zerothHomologyMk 𝒜 d a = 0 ↔ a ∈ zerothHomologyKernel 𝒜 d :=
  Submodule.Quotient.mk_eq_zero _

/-- The kernel of $A\to H_0(A)$ in degree zero is $\partial(A_1)$. -/
theorem zerothHomologyMk_eq_zero_iff_of_mem {a : A} (ha : a ∈ 𝒜 0) :
    zerothHomologyMk 𝒜 d a = 0 ↔ ∃ b ∈ 𝒜 1, d b = a :=
  zerothHomologyMk_eq_zero_iff.trans (mem_zerothHomologyKernel_iff_of_mem ha)

/-- The class of an element is the class of its component of degree zero. -/
theorem zerothHomologyMk_decompose_zero (a : A) :
    zerothHomologyMk 𝒜 d (decompose 𝒜 a 0 : A) = zerothHomologyMk 𝒜 d a :=
  ((Submodule.Quotient.eq _).2 (sub_decompose_zero_mem_zerothHomologyKernel a)).symm

/-- Every homogeneous element of $H_0(A)$ of cohomological degree `n` is the class of a cycle
of `A` of cohomological degree `n`. -/
theorem exists_zerothHomologyMk_eq {n : ℤ} {y : A ⧸ zerothHomologyKernel 𝒜 d}
    (hy : y ∈ zerothHomologyGrade 𝒜 d n) :
    ∃ x ∈ cohomologicalGrade 𝒜 n, d x = 0 ∧ zerothHomologyMk 𝒜 d x = y := by
  by_cases hn : n = 0
  · obtain ⟨a, rfl⟩ := zerothHomologyMk_surjective y
    refine ⟨(decompose 𝒜 a 0 : A), ?_, ?_, zerothHomologyMk_decompose_zero a⟩
    · rw [hn, cohomologicalGrade_zero]
      exact SetLike.coe_mem _
    · exact IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (SetLike.coe_mem _)
  · exact ⟨0, zero_mem _, map_zero _, by rw [map_zero, eq_zero_of_mem_zerothHomologyGrade hn hy]⟩

/-- If `A` is acyclic in positive degrees, a cycle of `A` whose class in $H_0(A)$ vanishes is a
boundary. -/
theorem exists_d_eq_of_zerothHomologyMk_eq_zero
    (hexact : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → d a = 0 → ∃ b ∈ 𝒜 (m + 1), d b = a)
    {n : ℤ} {x : A} (hx : x ∈ cohomologicalGrade 𝒜 n) (hdx : d x = 0)
    (h : zerothHomologyMk 𝒜 d x = 0) : ∃ z ∈ cohomologicalGrade 𝒜 (n - 1), d z = x := by
  by_cases hn : n ≤ 0
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hn
    rw [cohomologicalGrade_neg_natCast] at hx
    have hm : (-(m : ℤ) - 1) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hm, cohomologicalGrade_neg_natCast]
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact (zerothHomologyMk_eq_zero_iff_of_mem hx).1 h
    · exact hexact m x hpos hx hdx
  · exact ⟨0, zero_mem _, by
      rw [map_zero, eq_zero_of_mem_cohomologicalGrade_of_pos 𝒜 (by lia) hx]⟩

variable (𝒜 d)

/-- **The augmentation** $A\to H_0(A)$ of a differential graded algebra graded by `ℕ`, a
homomorphism of DG modules from `A` acting on itself on the right. -/
noncomputable def zerothHomologyAugmentation :
    DifferentialGradedModule.regularModule (regradedDifferentialGradedAlgebra 𝒜 d) ⟶
      zerothHomologyModule 𝒜 d where
  toFun := zerothHomologyMk 𝒜 d
  map_smul _ _ := rfl
  map_grading n x hx := by
    by_cases hn : n = 0
    · rw [hn]
      exact mem_zerothHomologyGrade_zero (𝒜 := 𝒜) (d := d) _
    · have h0 : zerothHomologyMk 𝒜 d (show A from x) = 0 :=
        (zerothHomologyMk_eq_zero_iff (𝒜 := 𝒜) (d := d)).2
          (mem_zerothHomologyKernel_of_mem_cohomologicalGrade hn hx)
      exact h0 ▸ zero_mem _
  map_d := LinearMap.ext fun x ↦ (zerothHomologyMk_eq_zero_iff (𝒜 := 𝒜) (d := d)).2
    (d_mem_zerothHomologyKernel (show A from x))

/-- The augmentation is the quotient map $A\to H_0(A)$. -/
theorem zerothHomologyAugmentation_toFun :
    (zerothHomologyAugmentation 𝒜 d).toFun = zerothHomologyMk 𝒜 d :=
  rfl

/-- The augmentation is surjective. -/
theorem zerothHomologyAugmentation_surjective :
    Function.Surjective (zerothHomologyAugmentation 𝒜 d).toFun :=
  zerothHomologyMk_surjective (𝒜 := 𝒜) (d := d)

variable {𝒜 d}

/-- **The augmentation $A\to H_0(A)$ is a quasi-isomorphism** when `A` is acyclic in positive
degrees: every cycle of positive degree is a boundary. -/
theorem quasiIso_zerothHomologyAugmentation
    (hexact : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → d a = 0 → ∃ b ∈ 𝒜 (m + 1), d b = a) :
    QuasiIso ((DifferentialGradedModule.forgetToCochainComplex _).map
      (zerothHomologyAugmentation 𝒜 d)) :=
  DifferentialGradedModule.General.quasiIso_of_isQuasiIsomorphism _ fun _ ↦
    ⟨fun _ hy _ ↦
      let ⟨x, hx, hdx, hxy⟩ := exists_zerothHomologyMk_eq (𝒜 := 𝒜) (d := d) hy
      ⟨x, hx, hdx, 0, zero_mem _, (sub_eq_zero.2 hxy.symm).symm⟩,
    fun _ hx hdx ⟨_, _, hz⟩ ↦ exists_d_eq_of_zerothHomologyMk_eq_zero hexact hx hdx hz.symm⟩

end DividedPowers.TateResolution
