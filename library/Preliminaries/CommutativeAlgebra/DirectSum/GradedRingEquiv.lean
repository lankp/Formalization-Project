/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DirectSum/GradedRingEquiv.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.DirectSum.Ring

/-!
# Isomorphisms of graded rings from their parts

## Main definitions

* `DirectSum.gradedCongr`: the isomorphism `(⨁ i, A i) ≃+ ⨁ i, B i` given by isomorphisms
  `A i ≃+ B i`.
* `DirectSum.gradedCongrRingEquiv`: the ring isomorphism, if these respect the multiplication.

## Implementation notes

`DirectSum.gradedCongr` is `DirectSum.congrAddEquiv` without its ring of scalars, which instance
search cannot determine.
-/

@[expose] public section

open scoped DirectSum

namespace DirectSum

variable {ι : Type*} [DecidableEq ι]
  {A : ι → Type*} [∀ i, AddCommMonoid (A i)]
  {B : ι → Type*} [∀ i, AddCommMonoid (B i)]
  (e : ∀ i, A i ≃+ B i)

/-- The isomorphism `(⨁ i, A i) ≃+ ⨁ i, B i` that is `e i` in degree `i`. -/
def gradedCongr : (⨁ i, A i) ≃+ ⨁ i, B i where
  toFun := DirectSum.map fun i ↦ (e i).toAddMonoidHom
  invFun := DirectSum.map fun i ↦ (e i).symm.toAddMonoidHom
  map_add' := map_add (DirectSum.map fun i ↦ (e i).toAddMonoidHom)
  left_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i a => rw [map_of, map_of]; simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | of i b => rw [map_of, map_of]; simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- `DirectSum.gradedCongr e` sends the homogeneous element `of A i x` to `of B i (e i x)`. -/
@[simp]
theorem gradedCongr_of (i : ι) (x : A i) : gradedCongr e (of A i x) = of B i (e i x) :=
  map_of (fun i ↦ (e i).toAddMonoidHom) i x

section Mul

variable [AddMonoid ι] [GNonUnitalNonAssocSemiring A] [GNonUnitalNonAssocSemiring B]

/-- If the isomorphisms `e i` respect the graded multiplication, then `gradedCongr e` is
multiplicative. -/
theorem gradedCongr_mul_of_gMul
    (hmul : ∀ (i j : ι) (x : A i) (y : A j),
      e (i + j) (GradedMonoid.GMul.mul x y) = GradedMonoid.GMul.mul (e i x) (e j y))
    (a b : ⨁ i, A i) :
    gradedCongr e (a * b) = gradedCongr e a * gradedCongr e b := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of i x =>
      induction b using DirectSum.induction_on with
      | zero => simp
      | of j y => rw [of_mul_of, gradedCongr_of, gradedCongr_of, gradedCongr_of, of_mul_of, hmul]
      | add y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', mul_add]
  | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', add_mul]

end Mul

section Semiring

variable [AddMonoid ι] [GSemiring A] [GSemiring B]

/-- The ring isomorphism of direct sums given by isomorphisms `e i` that respect the graded
multiplication. -/
def gradedCongrRingEquiv
    (hmul : ∀ (i j : ι) (x : A i) (y : A j),
      e (i + j) (GradedMonoid.GMul.mul x y) = GradedMonoid.GMul.mul (e i x) (e j y)) :
    (⨁ i, A i) ≃+* ⨁ i, B i :=
  { gradedCongr e with map_mul' := gradedCongr_mul_of_gMul e hmul }

/-- The ring isomorphism `DirectSum.gradedCongrRingEquiv e hmul` is `DirectSum.gradedCongr e` on
elements. -/
@[simp]
theorem gradedCongrRingEquiv_apply
    (hmul : ∀ (i j : ι) (x : A i) (y : A j),
      e (i + j) (GradedMonoid.GMul.mul x y) = GradedMonoid.GMul.mul (e i x) (e j y))
    (a : ⨁ i, A i) :
    gradedCongrRingEquiv e hmul a = gradedCongr e a :=
  rfl

end Semiring

end DirectSum
