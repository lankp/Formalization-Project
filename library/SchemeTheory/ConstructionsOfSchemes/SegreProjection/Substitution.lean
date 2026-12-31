/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SegreProjection/Substitution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SegreEmbedding.PolyChart
public import SchemeTheory.ConstructionsOfSchemes.SegreEmbedding.SegreCharts

/-!
# The substitution homomorphisms of the Segre projections and their domains

For a variable `y_j` of the second group, `x_i ↦ x_i y_j` is a homomorphism of graded rings from the
polynomial ring on `X` to the Segre product, and similarly for the first group. The domains of the
induced morphisms cover `Proj` of the Segre product, and the morphisms are compatible at the level
of rings.

## Main definitions

* `DCAG.RingTheory.SegreProjection.substLeft R X Y j`: the `R`-algebra homomorphism from the
  polynomial ring on `X` to the Segre product sending `x_i` to the generator `x_i * y_j`.
* `DCAG.RingTheory.SegreProjection.substRight R X Y i`: the `R`-algebra homomorphism from the
  polynomial ring on `Y` that sends `y_j` to `x_i * y_j`.
* `DCAG.RingTheory.SegreProjection.substLeftGraded`,
  `DCAG.RingTheory.SegreProjection.substRightGraded`: the same maps as graded ring homomorphisms,
  from the total-degree grading to the grading of the Segre product.

## Main results

* `DCAG.RingTheory.SegreProjection.val_substLeft`: On a polynomial homogeneous of degree `d`,
  substituting `x_i
* `DCAG.RingTheory.SegreProjection.substLeft_mul_comm`: The substitutions at `y_j` and at `y_k`
  commute across two polynomials homogeneous of the same degree.

## References

* [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)
-/

@[expose] public section

open AlgebraicGeometry MvPolynomial
open DCAG.RingTheory.SegreProduct

namespace DCAG.RingTheory.SegreProjection

universe u v

variable (R : Type u) [CommRing R] (X Y : Type v)

/-! ### The substitutions -/

/-- For a variable `y_j` of the second group, the `R`-algebra homomorphism from the polynomial ring
on the first group into the Segre product that sends each `x_i` to `x_i * y_j`. -/
noncomputable def substLeft (j : Y) : MvPolynomial X R →ₐ[R] segre R X Y :=
  MvPolynomial.aeval fun i : X ↦ (⟨gen R X Y (i, j), gen_mem_segre R X Y (i, j)⟩ : segre R X Y)

/-- Substitution of `x_i * y_j` for `y_j`. -/
noncomputable def substRight (i : X) : MvPolynomial Y R →ₐ[R] segre R X Y :=
  MvPolynomial.aeval fun j : Y ↦ (⟨gen R X Y (i, j), gen_mem_segre R X Y (i, j)⟩ : segre R X Y)

/-- `substLeft j` sends the variable `x_i` to the generator `x_i * y_j`. -/
@[simp] theorem substLeft_X (j : Y) (i : X) :
    substLeft R X Y j (MvPolynomial.X i) =
      (⟨gen R X Y (i, j), gen_mem_segre R X Y (i, j)⟩ : segre R X Y) :=
  MvPolynomial.aeval_X _ _

/-- `substRight i` sends the variable `y_j` to the generator `x_i * y_j`. -/
@[simp] theorem substRight_X (i : X) (j : Y) :
    substRight R X Y i (MvPolynomial.X j) =
      (⟨gen R X Y (i, j), gen_mem_segre R X Y (i, j)⟩ : segre R X Y) :=
  MvPolynomial.aeval_X _ _

/-! ### The scaling formula -/

/-- The inclusion of the polynomial ring on `X` into the polynomial ring on `X ⊕ Y`. -/
noncomputable def inclLeft : MvPolynomial X R →+* MvPolynomial (X ⊕ Y) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i : X ↦ MvPolynomial.X (Sum.inl i)

/-- The inclusion of the polynomial ring on `Y` into the polynomial ring on `X ⊕ Y`. -/
noncomputable def inclRight : MvPolynomial Y R →+* MvPolynomial (X ⊕ Y) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun j : Y ↦ MvPolynomial.X (Sum.inr j)

/-- In the polynomial ring on `X ⊕ Y`, `substLeft j p` is `p` evaluated at
`x_i ↦ y_j * x_i`. -/
theorem val_substLeft_apply (j : Y) (p : MvPolynomial X R) :
    ((substLeft R X Y j p : segre R X Y) : MvPolynomial (X ⊕ Y) R) =
      MvPolynomial.eval₂ MvPolynomial.C
        (fun i : X ↦ MvPolynomial.X (Sum.inr j) * MvPolynomial.X (Sum.inl i)) p := by
  rw [← Subalgebra.val_apply, substLeft, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def,
    MvPolynomial.algebraMap_eq]
  congr 1
  funext i
  exact (gen_eq R X Y (i, j)).trans (mul_comm _ _)

/-- In the polynomial ring on `X ⊕ Y`, `substRight i q` is `q` evaluated at
`y_j ↦ x_i * y_j`. -/
theorem val_substRight_apply (i : X) (q : MvPolynomial Y R) :
    ((substRight R X Y i q : segre R X Y) : MvPolynomial (X ⊕ Y) R) =
      MvPolynomial.eval₂ MvPolynomial.C
        (fun j : Y ↦ MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)) q := by
  rw [← Subalgebra.val_apply, substRight, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def,
    MvPolynomial.algebraMap_eq]
  congr 1

/-- On a polynomial homogeneous of degree `d`, substituting `x_i * y_j` for `x_i` is the inclusion
into the polynomial ring on `X ⊕ Y` followed by multiplication by `y_j ^ d`. -/
theorem val_substLeft {d : ℕ} (j : Y) {p : MvPolynomial X R} (hp : p.IsHomogeneous d) :
    ((substLeft R X Y j p : segre R X Y) : MvPolynomial (X ⊕ Y) R) =
      MvPolynomial.X (Sum.inr j) ^ d * inclLeft R X Y p := by
  exact (val_substLeft_apply ..).trans
    (DCAG.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous _ _ _ hp)

/-- The analogue of `DCAG.RingTheory.SegreProjection.val_substLeft` for the other factor. -/
theorem val_substRight {d : ℕ} (i : X) {q : MvPolynomial Y R} (hq : q.IsHomogeneous d) :
    ((substRight R X Y i q : segre R X Y) : MvPolynomial (X ⊕ Y) R) =
      MvPolynomial.X (Sum.inl i) ^ d * inclRight R X Y q := by
  exact (val_substRight_apply ..).trans
    (DCAG.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous _ _ _ hq)

/-! ### The compatibility identity -/

/-- The substitutions at `y_j` and at `y_k` commute across two polynomials homogeneous of the same
degree. -/
theorem substLeft_mul_comm {d : ℕ} (j k : Y) {p q : MvPolynomial X R}
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d) :
    substLeft R X Y j p * substLeft R X Y k q =
      substLeft R X Y k p * substLeft R X Y j q := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, val_substLeft R X Y j hp, val_substLeft R X Y k hq,
    val_substLeft R X Y k hp, val_substLeft R X Y j hq]
  ring

/-- The analogue of `DCAG.RingTheory.SegreProjection.substLeft_mul_comm` for the other factor. -/
theorem substRight_mul_comm {d : ℕ} (i i' : X) {p q : MvPolynomial Y R}
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d) :
    substRight R X Y i p * substRight R X Y i' q =
      substRight R X Y i' p * substRight R X Y i q := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, val_substRight R X Y i hp, val_substRight R X Y i' hq,
    val_substRight R X Y i' hp, val_substRight R X Y i hq]
  ring

/-! ### The substitutions respect the gradings -/

/-- `substLeft j` factors through the polynomial ring on `X × Y`: it renames `x_i` to `z_{i j}`
and then applies the Segre presentation `z_{i j} ↦ x_i * y_j`. -/
theorem substLeft_eq_presentation_rename (j : Y) (p : MvPolynomial X R) :
    ((substLeft R X Y j p : segre R X Y) : MvPolynomial (X ⊕ Y) R) =
      MvPolynomial.aeval (gen R X Y) (MvPolynomial.rename (fun i : X ↦ (i, j)) p) := by
  rw [← Subalgebra.val_apply, substLeft, MvPolynomial.comp_aeval_apply]
  exact (MvPolynomial.aeval_rename (fun i : X ↦ (i, j)) (gen R X Y) p).symm

/-- `substRight i` factors through the polynomial ring on `X × Y`: it renames `y_j` to `z_{i j}`
and then applies the Segre presentation `z_{i j} ↦ x_i * y_j`. -/
theorem substRight_eq_presentation_rename (i : X) (q : MvPolynomial Y R) :
    ((substRight R X Y i q : segre R X Y) : MvPolynomial (X ⊕ Y) R) =
      MvPolynomial.aeval (gen R X Y) (MvPolynomial.rename (fun j : Y ↦ (i, j)) q) := by
  rw [← Subalgebra.val_apply, substRight, MvPolynomial.comp_aeval_apply]
  exact (MvPolynomial.aeval_rename (fun j : Y ↦ (i, j)) (gen R X Y) q).symm

/-- `substLeft j` sends a polynomial homogeneous of degree `d` into the degree-`d` piece of the
grading of the Segre product. -/
theorem substLeft_mem_grading {d : ℕ} (j : Y) {p : MvPolynomial X R}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule X R d) :
    substLeft R X Y j p ∈ grading R X Y d := by
  rw [mem_grading, substLeft_eq_presentation_rename]
  exact aeval_gen_mem_gradePiece R X Y
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (MvPolynomial.IsHomogeneous.rename_isHomogeneous
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp)))

/-- `substRight i` sends a polynomial homogeneous of degree `d` into the degree-`d` piece of the
grading of the Segre product. -/
theorem substRight_mem_grading {d : ℕ} (i : X) {q : MvPolynomial Y R}
    (hq : q ∈ MvPolynomial.homogeneousSubmodule Y R d) :
    substRight R X Y i q ∈ grading R X Y d := by
  rw [mem_grading, substRight_eq_presentation_rename]
  exact aeval_gen_mem_gradePiece R X Y
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (MvPolynomial.IsHomogeneous.rename_isHomogeneous
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hq)))

/-- The substitution of `x_i * y_j` for `x_i`, as a homomorphism of graded rings. -/
noncomputable def substLeftGraded (j : Y) :
    MvPolynomial.homogeneousSubmodule X R →+*ᵍ grading R X Y where
  toRingHom := (substLeft R X Y j).toRingHom
  map_mem {_ _} hx := substLeft_mem_grading R X Y _ hx

/-- The substitution of `x_i * y_j` for `y_j`, as a homomorphism of graded rings. -/
noncomputable def substRightGraded (i : X) :
    MvPolynomial.homogeneousSubmodule Y R →+*ᵍ grading R X Y where
  toRingHom := (substRight R X Y i).toRingHom
  map_mem {_ _} hx := substRight_mem_grading R X Y _ hx

/-- The underlying map of `substLeftGraded j` is `substLeft j`. -/
@[simp] theorem substLeftGraded_apply (j : Y) (p : MvPolynomial X R) :
    substLeftGraded R X Y j p = substLeft R X Y j p :=
  rfl

/-- The underlying map of `substRightGraded i` is `substRight i`. -/
@[simp] theorem substRightGraded_apply (i : X) (q : MvPolynomial Y R) :
    substRightGraded R X Y i q = substRight R X Y i q :=
  rfl

end DCAG.RingTheory.SegreProjection

/-! ### The domains of definition cover `Proj` of the Segre product -/

namespace DCAG.AlgebraicGeometry.SegreProjection

open DCAG.RingTheory.SegreProjection

universe u v

variable (R : Type u) [CommRing R] (X Y : Type v) [GradedAlgebra (grading R X Y)]

omit [GradedAlgebra (grading R X Y)] in
/-- `substLeftGraded j` sends the variable `x_i` to the generator `x_i * y_j`. -/
theorem substLeftGraded_X (j : Y) (i : X) :
    substLeftGraded R X Y j (MvPolynomial.X i) = SegreCharts.genSub R X Y (i, j) := by
  exact (substLeftGraded_apply ..).trans (substLeft_X ..)

omit [GradedAlgebra (grading R X Y)] in
/-- `substRightGraded i` sends the variable `y_j` to the generator `x_i * y_j`. -/
theorem substRightGraded_X (i : X) (j : Y) :
    substRightGraded R X Y i (MvPolynomial.X j) = SegreCharts.genSub R X Y (i, j) := by
  exact (substRightGraded_apply ..).trans (substRight_X ..)

end DCAG.AlgebraicGeometry.SegreProjection
