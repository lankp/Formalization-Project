/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SegreEmbedding/SegreRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The Segre product of two polynomial rings, as a graded ring

Let `R` be a commutative ring and let `X` and `Y` be two index types. The *Segre product* is the
subalgebra of `R[x_i, y_j]` spanned by the monomials `x^α y^β` with `|α| = |β|`, graded by this
common degree.

## Main definitions

* `DCAG.RingTheory.SegreProduct.weightLeft`, `DCAG.RingTheory.SegreProduct.weightRight`: the two
  weights on `X ⊕ Y` recording the degree in each group of variables.
* `DCAG.RingTheory.SegreProduct.gradePiece`: The degree-`n` piece of the Segre product, inside the
  polynomial ring on `X ⊕ Y`: the polynomials all of whose monomials have degree `n` in the `x`
  variables and degree `n` in the `y` variables.
* `DCAG.RingTheory.SegreProduct.segre`: The Segre product of the two polynomial rings, as a
  subalgebra of the polynomial ring on `X ⊕ Y`: the span of the monomials whose degree in the `x`
  variables equals their degree in the `y` variables.
* `DCAG.RingTheory.SegreProduct.grading`: The degree-`n` component of the Segre product.
* `DCAG.RingTheory.SegreProduct.gradingGradedAlgebra`: The Segre product is a graded algebra, with
  degree-`n` component the span of the monomials of degree `n` in each group of variables.

## Main results

* `DCAG.RingTheory.SegreProduct.gradePiece_mul_le`: The product of the pieces of degrees `a` and `b`
  lies in the piece of degree `a + b`.
* `DCAG.RingTheory.SegreProduct.grading_isInternal`: The Segre product is the internal direct sum of
  its components.
-/

@[expose] public section

open MvPolynomial Finsupp DirectSum

namespace DCAG.RingTheory.SegreProduct

/-- The weight on `X ⊕ Y` recording the degree in the first group of variables. -/
def weightLeft (X Y : Type*) : X ⊕ Y → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)

/-- The weight on `X ⊕ Y` recording the degree in the second group of variables. -/
def weightRight (X Y : Type*) : X ⊕ Y → ℕ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

/-- The left weight of a variable of the first group is `1`. -/
@[simp] theorem weightLeft_inl {X Y : Type*} (i : X) :
    weightLeft X Y (Sum.inl i) = 1 := rfl

/-- The left weight of a variable of the second group is `0`. -/
@[simp] theorem weightLeft_inr {X Y : Type*} (j : Y) :
    weightLeft X Y (Sum.inr j) = 0 := rfl

/-- The right weight of a variable of the first group is `0`. -/
@[simp] theorem weightRight_inl {X Y : Type*} (i : X) :
    weightRight X Y (Sum.inl i) = 0 := rfl

/-- The right weight of a variable of the second group is `1`. -/
@[simp] theorem weightRight_inr {X Y : Type*} (j : Y) :
    weightRight X Y (Sum.inr j) = 1 := rfl

variable (R : Type*) [CommRing R] (X Y : Type*)

/-! ### The degree pieces inside the ambient polynomial ring -/

/-- The degree-`n` piece of the Segre product, inside the polynomial ring on `X ⊕ Y`: the
polynomials all of whose monomials have degree `n` in the `x` variables and degree `n` in the
`y` variables. -/
noncomputable def gradePiece (n : ℕ) : Submodule R (MvPolynomial (X ⊕ Y) R) :=
  weightedHomogeneousSubmodule R (weightLeft X Y) n ⊓
    weightedHomogeneousSubmodule R (weightRight X Y) n

/-- The polynomial `1` lies in the degree-`0` piece. -/
theorem one_mem_gradePiece : (1 : MvPolynomial (X ⊕ Y) R) ∈ gradePiece R X Y 0 :=
  ⟨isWeightedHomogeneous_one R _, isWeightedHomogeneous_one R _⟩

/-- The product of the pieces of degrees `a` and `b` lies in the piece of degree `a + b`. -/
theorem gradePiece_mul_le (a b : ℕ) :
    gradePiece R X Y a * gradePiece R X Y b ≤ gradePiece R X Y (a + b) :=
  Submodule.mul_le.mpr fun _ hx _ hy ↦ ⟨hx.1.mul hy.1, hx.2.mul hy.2⟩

/-! ### The Segre product as a subalgebra -/

/-- The Segre product of the two polynomial rings, as a subalgebra of the polynomial ring on
`X ⊕ Y`: the span of the monomials whose degree in the `x` variables equals their degree in the
`y` variables. -/
noncomputable def segre : Subalgebra R (MvPolynomial (X ⊕ Y) R) :=
  Submodule.toSubalgebra (⨆ n : ℕ, gradePiece R X Y n)
    (Submodule.mem_iSup_of_mem 0 (one_mem_gradePiece R X Y))
    (by
      have h : (⨆ n : ℕ, gradePiece R X Y n) * (⨆ n : ℕ, gradePiece R X Y n) ≤
          ⨆ n : ℕ, gradePiece R X Y n := by
        rw [Submodule.iSup_mul]
        refine iSup_le fun a ↦ ?_
        rw [Submodule.mul_iSup]
        refine iSup_le fun b ↦ ?_
        exact (gradePiece_mul_le R X Y a b).trans (le_iSup _ (a + b))
      exact fun x y hx hy ↦ Submodule.mul_le.mp h x hx y hy)

/-- A polynomial lies in the Segre product if and only if it lies in the supremum of the degree
pieces. -/
theorem mem_segre_iff {p : MvPolynomial (X ⊕ Y) R} :
    p ∈ segre R X Y ↔ p ∈ ⨆ n : ℕ, gradePiece R X Y n :=
  Iff.rfl

/-- Each degree piece is contained in the Segre product. -/
theorem gradePiece_le_segre (n : ℕ) :
    gradePiece R X Y n ≤ (segre R X Y).toSubmodule :=
  le_iSup _ n

/-- An element of a degree piece lies in the Segre product. -/
theorem mem_segre_of_mem_gradePiece {n : ℕ} {p : MvPolynomial (X ⊕ Y) R}
    (hp : p ∈ gradePiece R X Y n) : p ∈ segre R X Y :=
  gradePiece_le_segre R X Y n hp

/-! ### The grading of the Segre product -/

/-- The degree-`n` component of the Segre product. -/
noncomputable def grading (n : ℕ) : Submodule R (segre R X Y) :=
  (gradePiece R X Y n).comap (segre R X Y).val.toLinearMap

/-- An element of the Segre product lies in its degree-`n` component if and only if, as a
polynomial, it lies in the degree-`n` piece. -/
@[simp] theorem mem_grading {n : ℕ} {x : segre R X Y} :
    x ∈ grading R X Y n ↔ (x : MvPolynomial (X ⊕ Y) R) ∈ gradePiece R X Y n :=
  Iff.rfl

/-- The components of the Segre product form a graded monoid. -/
instance gradingGradedMonoid : SetLike.GradedMonoid (grading R X Y) where
  one_mem := one_mem_gradePiece R X Y
  mul_mem _ _ _ _ hx hy := gradePiece_mul_le R X Y _ _ (Submodule.mul_mem_mul hx hy)

/-- The degree-`n` component of an element of the Segre product, as a polynomial, is its component
of degree `n` in the `x` variables. -/
private theorem weightedHomogeneousComponent_coe (z : ⨁ n, grading R X Y n) (n : ℕ) :
    weightedHomogeneousComponent (weightLeft X Y) n
        (DirectSum.coeAddMonoidHom (grading R X Y) z : segre R X Y) =
      ((z n : segre R X Y) : MvPolynomial (X ⊕ Y) R) := by
  classical
  induction z using DirectSum.induction_on with
  | zero => simp
  | of m x =>
    rw [DirectSum.coeAddMonoidHom_of, weightedHomogeneousComponent_of_mem
      (show ((x : segre R X Y) : MvPolynomial (X ⊕ Y) R) ∈ _ from x.2.1)]
    split_ifs with h
    · subst h
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
  | add x y hx hy => simp [hx, hy]

/-- The Segre product is the internal direct sum of its components. -/
theorem grading_isInternal : DirectSum.IsInternal (grading R X Y) := by
  constructor
  · intro z z' h
    refine DFinsupp.ext fun n ↦ Subtype.ext (Subtype.ext ?_)
    rw [← weightedHomogeneousComponent_coe, ← weightedHomogeneousComponent_coe, h]
  · intro y
    obtain ⟨w, hw⟩ := Submodule.iSup_induction (motive := fun a : MvPolynomial (X ⊕ Y) R ↦
        ∃ w : ⨁ n, grading R X Y n,
          ((DirectSum.coeAddMonoidHom (grading R X Y) w : segre R X Y) :
            MvPolynomial (X ⊕ Y) R) = a)
        (gradePiece R X Y) ((mem_segre_iff R X Y).mp y.2)
        (fun n a ha ↦
          ⟨DirectSum.of _ n ⟨⟨a, mem_segre_of_mem_gradePiece R X Y ha⟩, ha⟩, by simp⟩)
        ⟨0, by simp⟩ (by rintro a b ⟨wa, rfl⟩ ⟨wb, rfl⟩; exact ⟨wa + wb, by simp⟩)
    exact ⟨w, Subtype.ext hw⟩

/-- The Segre product is a graded algebra, with degree-`n` component the span of the monomials
of degree `n` in each group of variables. -/
@[instance_reducible]
noncomputable def gradingGradedAlgebra : GradedAlgebra (grading R X Y) :=
  letI := (grading_isInternal R X Y).chooseDecomposition
  { __ := gradingGradedMonoid R X Y
    __ := (grading_isInternal R X Y).chooseDecomposition }

end DCAG.RingTheory.SegreProduct
