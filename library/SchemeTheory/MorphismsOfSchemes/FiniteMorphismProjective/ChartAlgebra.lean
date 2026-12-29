/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteMorphismProjective/ChartAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Away

/-!
# A module-finite algebra is a quotient of the standard affine chart of `Proj R[T₀, …, Tₙ]`

Let `A` be an `R`-algebra generated as an `R`-module by a family `a` indexed by the nonzero
variables of `R[T₀, …, Tₙ]`. The degree-zero homogeneous localization
`R[T]_{(T₀)}` is the polynomial ring `R[Y_j : j ≠ 0]` on the affine coordinates `T_j / T₀`
(`DCAG.AlgebraicGeometry.ProjPolyChart.chartEquiv`), so sending `Y_j` to `a j` defines a ring
homomorphism `R[T]_{(T₀)} → A`, and that homomorphism is **surjective**: its image is an
`R`-subalgebra containing every `a j`, hence contains the `R`-module they span, which is `A`.

This is the algebraic content of the proof of [Stacks, Tag 0B3I]: the source writes the
surjection as `R[x₁, …, xₙ] → A`, `xᵢ ↦ aᵢ`, and reads it as the statement that
`Spec A → 𝐀ⁿ_S = D₊(T₀) ⊆ 𝐏ⁿ_S` is a closed immersion. Nothing here is geometric; the passage
to schemes is in `SchemeTheory.MorphismsOfSchemes.FiniteMorphismProjective.Basic`.

## Main definitions

family.

## Main results

* `DCAG.FiniteMorphismProjective.projZeroRingHom'_comp_algebraMap`: the coefficient ring maps to
  the degree-zero part of the grading by the structure map, so the structure morphism of
  `Proj R[T]` used in this repository is the one the chart identification is stated against.

## References

* [Stacks Project, Tag 0B3I](https://stacks.math.columbia.edu/tag/0B3I)
-/

@[expose] public noncomputable section

open MvPolynomial HomogeneousLocalization
open DCAG.AlgebraicGeometry.ProjPolyChart

namespace DCAG.FiniteMorphismProjective

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A] (n : ℕ)
  (a : {j : Fin (n + 1) // j ≠ 0} → A)

/-! ### The evaluation on the standard chart -/

/-- **The degree-zero part of the grading receives the coefficient ring by its structure map.**
Taking the degree-zero component of a constant polynomial is the identity on it. -/
public theorem projZeroRingHom'_comp_algebraMap :
    (GradedRing.projZeroRingHom' (polyGrading R n)).comp
        (algebraMap R (MvPolynomial (Fin (n + 1)) R)) =
      algebraMap R (polyGrading R n 0) := by
  refine RingHom.ext fun r => ?_
  have hc : (MvPolynomial.C r : MvPolynomial (Fin (n + 1)) R) =
      ((algebraMap R (polyGrading R n 0) r : polyGrading R n 0) :
        MvPolynomial (Fin (n + 1)) R) := by
    rw [SetLike.GradeZero.coe_algebraMap]
    simp [MvPolynomial.algebraMap_eq]
  rw [RingHom.comp_apply, show (algebraMap R (MvPolynomial (Fin (n + 1)) R)) r =
    MvPolynomial.C r from rfl, hc,
    GradedRing.projZeroRingHom'_apply_coe]

end DCAG.FiniteMorphismProjective

end
