/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Koszul/Sheaf/GradedLeibniz.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Differential

/-!
# The Leibniz rule for the Koszul differential

## Main definitions

* `PresheafOfModules.exteriorKoszulDOf`: the Koszul differential from degree `p` to degree `q`, for
  `p = q + 1`.

## Main results

* `Koszul.contraction_mul_of_mem_intPiece`: Let `a` have degree `n`. Contraction by `φ` sends `a *
  b` to `φ(a) * b + (-1)^n • a * φ(b)`.
* `PresheafOfModules.exteriorAlgebraPieceVal_exteriorKoszulDOf`: on sections, the Koszul
  differential is contraction by the linear form.
* `PresheafOfModules.exteriorKoszulDOf_comp_exteriorKoszulDOf`: the square of the Koszul
  differential is zero.
* `PresheafOfModules.exteriorAlgebraPieceVal_exteriorKoszulDOf_mul`: the Koszul differential of a
  product `x ∧ y`, with `x` of degree `p`, is `dx ∧ y + (-1)^p x ∧ dy`.

## References

* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
-/

@[expose] public section

open CategoryTheory Opposite

open scoped ExteriorAlgebra

universe v u w a

namespace Koszul

variable {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]

/-- The signs `Int.negOnePow k` and `(-1) ^ k` act in the same way on the exterior algebra. -/
theorem negOnePow_natCast_zsmul (k : ℕ) (z : ExteriorAlgebra R E) :
    ((Int.negOnePow (k : ℤ) : ℤ)) • z = ((-1 : R) ^ k) • z := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, one_smul, Int.negOnePow_even (k : ℤ) (by exact_mod_cast h),
      Units.val_one, one_zsmul]
  · rw [h.neg_one_pow, Int.negOnePow_odd (k : ℤ) (by exact_mod_cast h), Units.val_neg,
      Units.val_one, neg_zsmul, one_zsmul, neg_smul, one_smul]

/-- Let `a` have degree `n`.  Contraction by `φ` sends `a * b` to `φ(a) * b + (-1)^n • a * φ(b)`. -/
theorem contraction_mul_of_mem_intPiece (φ : Module.Dual R E) (n : ℤ)
    {a : ExteriorAlgebra R E} (ha : a ∈ ExteriorAlgebra.intPiece R E n)
    (b : ExteriorAlgebra R E) :
    contraction φ (a * b) =
      contraction φ a * b + (Int.negOnePow n : ℤ) • (a * contraction φ b) := by
  cases n with
  | ofNat k =>
    exact ((differentialGradedAlgebra φ).differential_mul_of_mem k ha b).trans
      (congrArg (fun t ↦ contraction φ a * b + t) (negOnePow_natCast_zsmul k _).symm)
  | negSucc k =>
    rw [ExteriorAlgebra.eq_zero_of_mem_intPiece_of_neg R E (by lia) ha]
    simp

end Koszul

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  {F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)}
  (φ : ExteriorFunctional.{v, u, w, a} F)

/-- The Koszul differential from degree `p` to degree `q`, for `p = q + 1`. -/
noncomputable def exteriorKoszulDOf {p q : ℤ} (h : q + 1 = p) :
    exteriorAlgebraPiece p F ⟶ exteriorAlgebraPiece q F :=
  h ▸ exteriorKoszulD F φ q

/-- On sections, the Koszul differential is contraction by the linear form. -/
theorem exteriorAlgebraPieceVal_exteriorKoszulDOf {p q : ℤ} (h : q + 1 = p) (X : Cᵒᵖ)
    (z : (exteriorAlgebraPiece p F).obj X) :
    exteriorAlgebraPieceVal q F X (Hom.app (exteriorKoszulDOf φ h) X z) =
      Koszul.contraction (φ.dual X) (exteriorAlgebraPieceVal p F X z) := by
  subst h
  exact exteriorAlgebraPieceVal_exteriorKoszulD F φ q X z

/-- The square of the Koszul differential is zero. -/
theorem exteriorKoszulDOf_comp_exteriorKoszulDOf {p q r : ℤ} (h : q + 1 = p) (h' : r + 1 = q) :
    exteriorKoszulDOf φ h ≫ exteriorKoszulDOf φ h' = 0 := by
  subst h'
  subst h
  exact exteriorKoszulD_comp_exteriorKoszulD F φ r

/-- The Koszul differential of a product `x ∧ y`, with `x` of degree `p`, is `dx ∧ y + (-1)^p x ∧
dy`. -/
theorem exteriorAlgebraPieceVal_exteriorKoszulDOf_mul (p q : ℤ) {m n : ℤ} (h : n + 1 = m)
    (X : Cᵒᵖ) (x : (exteriorAlgebraPiece p F).obj X) (y : (exteriorAlgebraPiece q F).obj X)
    (z : (exteriorAlgebraPiece m F).obj X)
    (hz : exteriorAlgebraPieceVal m F X z =
      exteriorAlgebraPieceVal p F X x * exteriorAlgebraPieceVal q F X y) :
    exteriorAlgebraPieceVal n F X (Hom.app (exteriorKoszulDOf φ h) X z) =
      Koszul.contraction (φ.dual X) (exteriorAlgebraPieceVal p F X x) *
          exteriorAlgebraPieceVal q F X y +
        (Int.negOnePow p : ℤ) • (exteriorAlgebraPieceVal p F X x *
          Koszul.contraction (φ.dual X) (exteriorAlgebraPieceVal q F X y)) := by
  rw [exteriorAlgebraPieceVal_exteriorKoszulDOf, hz]
  exact Koszul.contraction_mul_of_mem_intPiece (φ.dual X) p x.2 _

end PresheafOfModules

end
