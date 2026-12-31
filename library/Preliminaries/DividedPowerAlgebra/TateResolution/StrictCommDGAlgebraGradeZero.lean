/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.StrictCommDGAlgebra

/-!
# A differential graded algebra as an algebra over its component of degree zero

The component $A_0$ of degree zero of a strictly graded-commutative differential graded algebra `A`
is a commutative ring, which lies in the center of `A` and in the kernel of the differential. So
`A` is a differential graded algebra over $A_0$. The ring $A_0$ acts on the homology $H_n(A)$
through its quotient $H_0(A)$.

## Main definitions

* `DividedPowers.TateResolution.StrictCommDGAlgebra.GradeZero`: the commutative ring $A_0$.
* `DividedPowers.TateResolution.StrictCommDGAlgebra.overGradeZero`: `A` as an algebra over $A_0$.

## Tags

differential graded algebra
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

open scoped DirectSum

namespace StrictCommDGAlgebra

variable {R : Type u} [CommRing R] (A : StrictCommDGAlgebra.{u, v} R)

/-- The component $A_0$ of degree zero. -/
def GradeZero : Type v :=
  SetLike.GradeZero.subring A.grade

noncomputable instance instCommRingGradeZero : CommRing A.GradeZero where
  __ : Ring A.GradeZero := inferInstanceAs (Ring (SetLike.GradeZero.subring A.grade))
  mul_comm a b := Subtype.ext <| by
    have := IsStrictlyGradedComm.graded_comm (𝒜 := A.grade) a.2 b.2
    rwa [zero_mul, pow_zero, one_smul] at this

/-- The inclusion $A_0 \to A$. -/
noncomputable def gradeZeroHom : A.GradeZero →+* A.carrier :=
  (SetLike.GradeZero.subring A.grade).subtype

variable {A} in
/-- An element of degree zero, as an element of $A_0$. -/
def GradeZero.mk (x : A.carrier) (hx : x ∈ A.grade 0) : A.GradeZero :=
  ⟨x, hx⟩

variable {A} in
/-- The inclusion $A_0 \to A$ sends an element `x` of degree zero, regarded as an element of $A_0$,
to `x`. -/
@[simp]
theorem gradeZeroHom_mk (x : A.carrier) (hx : x ∈ A.grade 0) :
    A.gradeZeroHom (GradeZero.mk x hx) = x :=
  rfl

variable {A} in
/-- The image of $A_0$ in `A` lies in degree zero. -/
theorem gradeZeroHom_mem_grade (a : A.GradeZero) : A.gradeZeroHom a ∈ A.grade 0 :=
  a.2

noncomputable instance instAlgebraGradeZero : Algebra A.GradeZero A.carrier :=
  RingHom.toAlgebra' A.gradeZeroHom fun a x ↦ by
    induction x using DirectSum.Decomposition.inductionOn A.grade with
    | zero => rw [mul_zero, zero_mul]
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
    | @homogeneous n x =>
      have := IsStrictlyGradedComm.graded_comm (𝒜 := A.grade) a.2 x.2
      rwa [zero_mul, pow_zero, one_smul] at this

/-- The ring $A_0$ acts on `A` by multiplication from the left. -/
theorem gradeZero_smul_def (a : A.GradeZero) (x : A.carrier) : a • x = A.gradeZeroHom a * x :=
  rfl

/-- The components of `A`, as submodules over $A_0$. -/
noncomputable def gradeOverGradeZero (n : ℕ) : Submodule A.GradeZero A.carrier where
  __ := (A.grade n).toAddSubmonoid
  smul_mem' a x hx := by
    have := SetLike.mul_mem_graded (A := A.grade) a.2 hx
    rwa [zero_add] at this

/-- The component of degree `n` of `A` as a submodule over $A_0$ has the same elements as the
component of degree `n` of `A`. -/
theorem mem_gradeOverGradeZero {n : ℕ} {x : A.carrier} :
    x ∈ A.gradeOverGradeZero n ↔ x ∈ A.grade n :=
  Iff.rfl

noncomputable instance instGradedAlgebraOverGradeZero : GradedAlgebra A.gradeOverGradeZero where
  __ : DirectSum.Decomposition A.gradeOverGradeZero :=
    { decompose' := A.graded.decompose'
      left_inv := A.graded.left_inv
      right_inv := A.graded.right_inv }
  one_mem := SetLike.GradedOne.one_mem (A := A.grade)
  mul_mem _ _ _ _ hx hy := SetLike.mul_mem_graded (A := A.grade) hx hy

instance instIsStrictlyGradedCommOverGradeZero : IsStrictlyGradedComm A.gradeOverGradeZero where
  graded_comm {i j x y} hx hy := by
    refine (IsStrictlyGradedComm.graded_comm (𝒜 := A.grade) hx hy).trans ?_
    rcases Nat.even_or_odd (i * j) with h | h
    · rw [h.neg_one_pow, h.neg_one_pow, one_smul, one_smul]
    · rw [h.neg_one_pow, h.neg_one_pow, neg_one_smul, neg_one_smul]
  odd_sq_zero hx := IsStrictlyGradedComm.odd_sq_zero (𝒜 := A.grade) hx

/-- The differential of `A` is linear over $A_0$. -/
noncomputable def differentialOverGradeZero : A.carrier →ₗ[A.GradeZero] A.carrier where
  __ := A.differential.toAddMonoidHom
  map_smul' a x := by
    change A.differential (A.gradeZeroHom a * x) = A.gradeZeroHom a * A.differential x
    induction x using DirectSum.Decomposition.inductionOn A.grade with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    | @homogeneous n x =>
      have ha := gradeZeroHom_mem_grade a
      rw [IsDifferentialGradedAlgebra.leibniz (𝒜 := A.grade) ha x.2,
        IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := A.grade) (d := A.differential) ha, zero_mul,
        zero_add, pow_zero, one_smul]

/-- A strictly graded-commutative differential graded algebra `A` is one over its component $A_0$ of
degree zero. -/
noncomputable def overGradeZero : StrictCommDGAlgebra.{v, v} A.GradeZero where
  carrier := A.carrier
  grade := A.gradeOverGradeZero
  differential := A.differentialOverGradeZero
  dga :=
    { d_grade_zero := fun hx ↦ IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := A.grade) hx
      d_mem := fun hx ↦ IsDifferentialGradedAlgebra.d_mem (𝒜 := A.grade) hx
      d_sq_zero := fun x ↦ IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := A.grade) x
      leibniz := fun {i j x y} hx hy ↦ by
        refine (IsDifferentialGradedAlgebra.leibniz (𝒜 := A.grade) hx hy).trans
          (congrArg _ ?_)
        rcases Nat.even_or_odd i with h | h
        · rw [h.neg_one_pow, h.neg_one_pow]
          exact (one_smul _ _).trans (one_smul _ _).symm
        · rw [h.neg_one_pow, h.neg_one_pow, neg_one_smul, neg_one_smul]
          rfl }

end StrictCommDGAlgebra

end DividedPowers.TateResolution
