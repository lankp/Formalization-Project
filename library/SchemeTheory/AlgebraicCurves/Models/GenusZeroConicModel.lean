/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/Models/GenusZeroConicModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicCurves.Models.SplitConicGenericFibre

/-!
# The split conic as a model of the projective line

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `π`, and let
`X = V(T₁T₂ - πT₀²) ⊆ ℙ²_R`. Then `X` is a regular proper model of `ℙ¹_K`, its generic fibre being
identified with `ℙ¹_K` by the parametrization `[u : v] ↦ [uv : v² : πu²]`, and its two
projections `[T₀ : T₁]` and `[T₂ : T₀]` to `ℙ¹_R` are morphisms of models, to `ℙ¹_R` with the
canonical identification of its generic fibre and with that identification twisted by the
scaling `[u : v] ↦ [πu : v]`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization

universe u

namespace DCAG.Models.GenusZero

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### The generic fibre -/

section Generic

open DCAG.AlgebraicGeometry.ProjBaseChange PlaneCurveModel

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {π : R}

/-- **The parametrization `ℙ¹_K ≅ V(T₁T₂ - aT₀²)`**, `[u : v] ↦ [uv : v² : au²]`, with inverse the
projection `[T₀ : T₁ : T₂] ↦ [T₀ : T₁]`. -/
def paramIso {a : K} (ha : a ≠ 0) : projectiveSpaceOverRing 1 (.of K) ≅ conicScheme a where
  hom := (polynomialComparison K 1).iso.hom ≫ parametrizationP ha
  inv := firstProjection a
  hom_inv_id := by rw [Category.assoc, parametrizationP_comp_firstProjection, Iso.hom_inv_id]
  inv_hom_id := firstProjection_comp_parametrizationP ha

end Generic

end DCAG.Models.GenusZero

end
