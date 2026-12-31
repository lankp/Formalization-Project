/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjGradedIdeal/NonnegTruncation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjGradedIdeal.PushforwardAlgebra

/-!
# The nonnegative truncation of a sheaf of graded algebras

The truncation `A_{≥0}` of a graded algebra `A` on a scheme `S` has the pieces of `A` in
nonnegative degrees and zero in negative ones.

## Main definitions

* `DCAG.AlgebraicGeometry.NonnegTruncation.nonnegTruncation`: the graded algebra `A_{≥0}`.
* `DCAG.AlgebraicGeometry.NonnegTruncation.nonnegSheafGradedAlgebra`: `A_{≥0}` for a commutative `A`
  with quasi-coherent pieces, as an algebra that has a relative `Proj`.
* `DCAG.AlgebraicGeometry.NonnegTruncation.pushforwardNonnegSheafGradedAlgebra`: the same for the
  direct image of a graded algebra.

## Main results

* `DCAG.AlgebraicGeometry.NonnegTruncation.isCommutative_nonnegTruncation`: `A_{≥0}` is commutative
  if `A` is.
* `DCAG.AlgebraicGeometry.NonnegTruncation.isQuasicoherent_piece`: its pieces are quasi-coherent if
  those of `A` are.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.SheafSymmetricAlgebra
open scoped ZeroObject

namespace DCAG.AlgebraicGeometry.NonnegTruncation

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

universe u

variable {S : Scheme.{u}}

local instance hasZeroObject_sheafOfModules :
    HasZeroObject (SheafOfModules.{u} S.ringCatSheaf) :=
  inferInstanceAs (HasZeroObject S.Modules)

variable (A : SheafOfModules.GradedAlgebra.{u, u} S.ringCatSheaf)

/-- A local section of a zero module is zero. -/
theorem eq_zero_of_isZero {M : SheafOfModules.{u} S.ringCatSheaf} (hM : IsZero M)
    (U : (S.Opens)ᵒᵖ) (x : M.val.obj U) : x = 0 := by
  simpa [show (0 : M ⟶ M).val = 0 from rfl] using
    congrArg (fun k : M ⟶ M ↦ k.val.app U x) (hM.eq_of_src (𝟙 M) 0)

/-- The pieces of `A_{≥0}`: those of `A` in nonnegative degrees, and zero in negative ones. -/
def piece : ℤ → SheafOfModules.{u} S.ringCatSheaf
  | .ofNat n => A.piece (.ofNat n)
  | .negSucc _ => 0

/-- In degree `n ≥ 0`, the piece of `A_{≥0}` is that of `A`. -/
theorem piece_ofNat (n : ℕ) : piece A (.ofNat n) = A.piece (.ofNat n) := rfl

/-- In degree `-(n + 1)`, the piece of `A_{≥0}` is zero. -/
@[simp] theorem piece_negSucc (n : ℕ) : piece A (.negSucc n) = 0 := rfl

/-- The piece of degree `-(n + 1)` is a zero object. -/
theorem isZero_piece_negSucc (n : ℕ) : IsZero (piece A (.negSucc n)) := isZero_zero _

/-- The pieces of negative degree are zero objects. -/
theorem isZero_piece_of_neg {i : ℤ} (hi : i < 0) : IsZero (piece A i) := by
  obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hi
  exact isZero_piece_negSucc A n

/-- If the pieces of `A` are quasi-coherent, so are those of `A_{≥0}`. -/
theorem isQuasicoherent_piece (hqc : ∀ n : ℤ, ((A.piece n : S.Modules)).IsQuasicoherent) :
    ∀ n : ℤ, ((piece A n : S.Modules)).IsQuasicoherent
  | .ofNat _ => hqc _
  | .negSucc a => HigherDirectImage.isQuasicoherent_of_isZero (R := S.ringCatSheaf)
      (isZero_piece_negSucc A a)

/-- The multiplication of `A_{≥0}`: that of `A` in nonnegative degrees, and zero otherwise. -/
def mul (i j : ℤ) : SheafOfModules.BilinearMap (piece A i) (piece A j) (piece A (i + j)) :=
  match i, j with
  | .ofNat _, .ofNat _ => A.mul _ _
  | .ofNat _, .negSucc _ => SheafOfModules.zeroBilinear _ _ _
  | .negSucc _, _ => SheafOfModules.zeroBilinear _ _ _

/-- In nonnegative degrees, the multiplication of `A_{≥0}` is that of `A`. -/
theorem mul_ofNat_ofNat (a b : ℕ) :
    mul A (.ofNat a) (.ofNat b) = A.mul (.ofNat a) (.ofNat b) := rfl

/-- A product is zero if its left factor has negative degree. -/
theorem mul_app_apply_eq_zero_of_neg_left (a : ℕ) (j : ℤ) (U : (S.Opens)ᵒᵖ)
    (x : (piece A (.negSucc a)).val.obj U) (y : (piece A j).val.obj U) :
    (mul A (.negSucc a) j).app U x y = 0 := rfl

/-- A product is zero if its right factor has negative degree. -/
theorem mul_app_apply_eq_zero_of_neg_right (i : ℤ) (b : ℕ) (U : (S.Opens)ᵒᵖ)
    (x : (piece A i).val.obj U) (y : (piece A (.negSucc b)).val.obj U) :
    (mul A i (.negSucc b)).app U x y = 0 := by
  rcases i with a | a <;> rfl

/-- The unit of `A_{≥0}`, which is that of `A`. -/
def one : (piece A 0).sections := A.one

/-- The unit of `A_{≥0}` has the values of the unit of `A`. -/
@[simp] theorem one_eval (U : (S.Opens)ᵒᵖ) : (one A).eval U = A.one.eval U := rfl

/-- Two sections that are zero, of pieces of equal degree, are heterogeneously equal. -/
private theorem heq_of_eq_zero {i j : ℤ} (h : i = j) {U : (S.Opens)ᵒᵖ}
    {x : (piece A i).val.obj U} {y : (piece A j).val.obj U} (hx : x = 0) (hy : y = 0) :
    HEq x y := by
  subst h
  exact heq_of_eq (hx.trans hy.symm)

/-- The multiplication of `A_{≥0}` is associative. -/
theorem mul_assoc (i j k : ℤ) (U : (S.Opens)ᵒᵖ) (x : (piece A i).val.obj U)
    (y : (piece A j).val.obj U) (z : (piece A k).val.obj U) :
    HEq ((mul A (i + j) k).app U ((mul A i j).app U x y) z)
      ((mul A i (j + k)).app U x ((mul A j k).app U y z)) := by
  rcases i with a | a <;> rcases j with b | b <;> rcases k with c | c
  · exact A.mul_assoc _ _ _ U x y z
  all_goals
    refine heq_of_eq_zero A (add_assoc _ _ _) ?_ ?_ <;>
      first
      | exact mul_app_apply_eq_zero_of_neg_right A _ _ U _ _
      | exact mul_app_apply_eq_zero_of_neg_left A _ _ U _ _
      | (rw [mul_app_apply_eq_zero_of_neg_right A _ _ U _ _, map_zero]
         try rw [AddMonoidHom.zero_apply])
      | (rw [mul_app_apply_eq_zero_of_neg_left A _ _ U _ _, map_zero]
         try rw [AddMonoidHom.zero_apply])

/-- The unit of `A_{≥0}` is a left unit. -/
theorem one_mul (i : ℤ) (U : (S.Opens)ᵒᵖ) (x : (piece A i).val.obj U) :
    HEq ((mul A 0 i).app U ((one A).eval U) x) x := by
  rcases i with a | a
  · exact A.one_mul _ U x
  · refine heq_of_eq_zero A (zero_add _) ?_ ?_
    · exact mul_app_apply_eq_zero_of_neg_right A 0 a U _ x
    · exact eq_zero_of_isZero (isZero_piece_negSucc A a) U x

/-- The unit of `A_{≥0}` is a right unit. -/
theorem mul_one (i : ℤ) (U : (S.Opens)ᵒᵖ) (x : (piece A i).val.obj U) :
    HEq ((mul A i 0).app U x ((one A).eval U)) x := by
  rcases i with a | a
  · exact A.mul_one _ U x
  · refine heq_of_eq_zero A (add_zero _) ?_ ?_
    · exact mul_app_apply_eq_zero_of_neg_left A a 0 U x _
    · exact eq_zero_of_isZero (isZero_piece_negSucc A a) U x

/-- The truncation `A_{≥0}` of a sheaf of graded algebras to nonnegative degrees. -/
def nonnegTruncation : SheafOfModules.GradedAlgebra.{u, u} S.ringCatSheaf where
  piece := piece A
  mul := mul A
  one := one A
  mul_assoc := mul_assoc A
  one_mul := one_mul A
  mul_one := mul_one A

/-- The pieces of `nonnegTruncation A` are `piece A`. -/
@[simp] theorem nonnegTruncation_piece (n : ℤ) :
    (nonnegTruncation A).piece n = piece A n := rfl

/-- The truncation `A_{≥0}` is zero in negative degrees. -/
theorem vanishesInNegativeDegrees_nonnegTruncation :
    VanishesInNegativeDegrees (nonnegTruncation A) :=
  fun _ hn U x ↦ eq_zero_of_isZero (isZero_piece_of_neg A hn) U x

/-- If `A` is commutative, so is `A_{≥0}`. -/
theorem isCommutative_nonnegTruncation (hcomm : IsCommutative A) :
    IsCommutative (nonnegTruncation A) := by
  intro i j U a b
  rcases i with p | p
  · rcases j with q | q
    · exact hcomm _ _ U a b
    · refine heq_of_eq_zero A (add_comm _ _) ?_ ?_
      · exact mul_app_apply_eq_zero_of_neg_right A _ q U a b
      · exact mul_app_apply_eq_zero_of_neg_left A q _ U b a
  · refine heq_of_eq_zero A (add_comm _ _) ?_ ?_
    · exact mul_app_apply_eq_zero_of_neg_left A p _ U a b
    · exact mul_app_apply_eq_zero_of_neg_right A _ p U b a

/-- The truncation `A_{≥0}` of a commutative graded algebra with quasi-coherent pieces, as a
`SheafGradedAlgebra`. -/
def nonnegSheafGradedAlgebra (hcomm : IsCommutative A)
    (hqc : ∀ n : ℤ, ((A.piece n : S.Modules)).IsQuasicoherent) :
    SheafGradedAlgebra S :=
  toSheafGradedAlgebra (nonnegTruncation A) (isCommutative_nonnegTruncation A hcomm)
    (vanishesInNegativeDegrees_nonnegTruncation A) (isQuasicoherent_piece A hqc)

section Pushforward

variable {X : Scheme.{u}} (p : X ⟶ S)
  (B : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf)

open DCAG.AlgebraicGeometry.PushforwardGradedAlgebra

/-- The truncation `(p_*B)_{≥0}` of the direct image of a commutative graded algebra `B` on `X`, as
a `SheafGradedAlgebra` on `S`, if the modules `p_*(B_n)` are quasi-coherent. -/
@[ega "II 8.6.1" "more general"]
def pushforwardNonnegSheafGradedAlgebra (hcomm : IsCommutative B)
    (hqc : ∀ n : ℤ,
      (((Scheme.Modules.pushforward p).obj (B.piece n) : S.Modules)).IsQuasicoherent) :
    SheafGradedAlgebra S :=
  nonnegSheafGradedAlgebra (pushforwardGradedAlgebra p B)
    (isCommutative_pushforwardGradedAlgebra p B hcomm) hqc

end Pushforward

end DCAG.AlgebraicGeometry.NonnegTruncation
