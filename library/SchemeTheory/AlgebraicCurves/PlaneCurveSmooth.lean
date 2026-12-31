/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/WeierstrassFamilySmooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; a part of the file; names, texts,
imports.
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.RingHom.Locally
public import Mathlib.RingTheory.RingHom.StandardSmooth

/-!
# The Jacobian criterion for affine plane curves

Let $R$ be a commutative ring and $f \in R[x_0, x_1]$. If the partial derivatives of $f$ generate
the unit ideal of $R[x_0, x_1]/(f)$, this algebra is locally standard smooth of relative dimension
one.

## Main definitions

* `MvPolynomial.planeCurvePresentation`: the presentation of $R[x_0, x_1]/(f)$ by two variables and
  one relation, matched to one of the variables.
* `MvPolynomial.planeCurveAwayPresentation`: the submersive presentation of its localization at
  $\partial f/\partial x_i$.

## Main results

* `MvPolynomial.locally_isStandardSmoothOfRelativeDimension_of_span_pderiv_eq_top`: the criterion.
* `AdjoinRoot.locally_isStandardSmoothOfRelativeDimension_of_equivMvPolynomial`: the passage to the
  presentation as a quotient of `R[X][Y]`.
-/

@[expose] public noncomputable section

universe u

namespace MvPolynomial

variable {R : Type u} [CommRing R] (f : MvPolynomial (Fin 2) R) (i : Fin 2)

/-- The presentation of `R[x₀, x₁] ⧸ (f)` by its two variables and the single relation `f`,
with the relation matched to the variable `xᵢ`. -/
def planeCurvePresentation :
    Algebra.PreSubmersivePresentation R (MvPolynomial (Fin 2) R ⧸ Ideal.span {f}) (Fin 2) (Fin 1) :=
  (Algebra.PreSubmersivePresentation.naive (v := fun _ : Fin 1 ↦ f) (fun _ ↦ i)
    (Function.injective_of_subsingleton _)).ofAlgEquiv
    (Ideal.quotientEquivAlgOfEq R (by rw [Set.range_const]))

/-- The Jacobian of `planeCurvePresentation f i` is the class of `∂f/∂xᵢ`. -/
theorem planeCurvePresentation_jacobian :
    (planeCurvePresentation f i).jacobian = Ideal.Quotient.mk _ (pderiv i f) := by
  rw [planeCurvePresentation, Algebra.PreSubmersivePresentation.jacobian_ofAlgEquiv,
    Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique,
    Algebra.PreSubmersivePresentation.jacobiMatrix_naive]
  rfl

variable (T : Type*) [CommRing T] [Algebra (MvPolynomial (Fin 2) R ⧸ Ideal.span {f}) T]
  [Algebra R T] [IsScalarTower R (MvPolynomial (Fin 2) R ⧸ Ideal.span {f}) T]
  [IsLocalization.Away (Ideal.Quotient.mk (Ideal.span {f}) (pderiv i f)) T]

/-- The submersive presentation of `(R[x₀, x₁] ⧸ (f))[1/(∂f/∂xᵢ)]` over `R`: the presentation of
`R[x₀, x₁] ⧸ (f)` by `planeCurvePresentation` followed by that of the localization. -/
def planeCurveAwayPresentation :
    Algebra.SubmersivePresentation R T (Unit ⊕ Fin 2) (Unit ⊕ Fin 1) where
  __ := (Algebra.PreSubmersivePresentation.localizationAway T
    (Ideal.Quotient.mk (Ideal.span {f}) (pderiv i f))).comp (planeCurvePresentation f i)
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, planeCurvePresentation_jacobian,
      Algebra.smul_def]
    exact (IsLocalization.Away.algebraMap_isUnit _).mul (IsLocalization.Away.algebraMap_isUnit _)

/-- The presentation `planeCurveAwayPresentation f i T` has dimension one. -/
theorem planeCurveAwayPresentation_dimension :
    (planeCurveAwayPresentation f i T).dimension = 1 := by
  simp [Algebra.Presentation.dimension]

include f i in
/-- **The basic open `D(∂f/∂xᵢ)` of a plane curve is standard smooth of relative dimension
one.** -/
theorem isStandardSmoothOfRelativeDimension_planeCurveAway :
    Algebra.IsStandardSmoothOfRelativeDimension 1 R T :=
  (planeCurveAwayPresentation f i T).isStandardSmoothOfRelativeDimension
    (planeCurveAwayPresentation_dimension f i T)

/-- **A plane curve whose partial derivatives generate the unit ideal is locally standard smooth
of relative dimension one.** If the classes of `∂f/∂x₀` and `∂f/∂x₁` generate the unit ideal of
`R[x₀, x₁] ⧸ (f)`, then `R → R[x₀, x₁] ⧸ (f)` is, locally on the target, standard smooth of
relative dimension one. -/
theorem locally_isStandardSmoothOfRelativeDimension_of_span_pderiv_eq_top
    (h : Ideal.span {Ideal.Quotient.mk (Ideal.span {f}) (pderiv 0 f),
      Ideal.Quotient.mk (Ideal.span {f}) (pderiv 1 f)} = ⊤) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R (MvPolynomial (Fin 2) R ⧸ Ideal.span {f})) := by
  refine ⟨_, h, fun t ht ↦ ?_⟩
  rw [← IsScalarTower.algebraMap_eq]
  refine (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1)).mpr ?_
  rcases ht with rfl | rfl
  · exact isStandardSmoothOfRelativeDimension_planeCurveAway f 0 _
  · exact isStandardSmoothOfRelativeDimension_planeCurveAway f 1 _

end MvPolynomial

namespace AdjoinRoot

variable {R : Type u} [CommRing R]

/-- If `R → R[x₀, x₁] ⧸ (p)` is locally standard smooth of relative dimension one, for `p` read
in `R[x₀, x₁]` through `Polynomial.Bivariate.equivMvPolynomial`, then so is `R → R[X][Y] ⧸ (p)`. -/
theorem locally_isStandardSmoothOfRelativeDimension_of_equivMvPolynomial
    (p : Polynomial (Polynomial R))
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R (MvPolynomial (Fin 2) R ⧸
        Ideal.span {Polynomial.Bivariate.equivMvPolynomial R p}))) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R (AdjoinRoot p)) := by
  let e : AdjoinRoot p ≃ₐ[R] MvPolynomial (Fin 2) R ⧸
      Ideal.span {Polynomial.Bivariate.equivMvPolynomial R p} :=
    Ideal.quotientEquivAlg (Ideal.span {p}) _ (Polynomial.Bivariate.equivMvPolynomial R)
      (by rw [Ideal.map_span, Set.image_singleton]; rfl)
  have := (RingHom.locally_respectsIso
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso).1 _ e.symm.toRingEquiv h
  convert this
  exact RingHom.ext fun a ↦ (e.symm.commutes a).symm

end AdjoinRoot
