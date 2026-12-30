/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/Models/PlaneCurveModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import SchemeTheory.AlgebraicCurves.ProjectiveChart.HypersurfaceFinitePresentation
public import SchemeTheory.CohomologyOfSchemes.ProjCoherentCohomologyFinite.ProjToSpec
public import SchemeTheory.Divisors.ProjIdealSheaf.Basic
public import SchemeTheory.Divisors.ProjSaturation.VPlus

/-!
# Plane curves over a ring, cut out by one homogeneous equation

Let `R` be a commutative ring and let `F ∈ R[T₀, T₁, T₂]` be homogeneous. The closed subscheme

`V(F) = Proj (R[T₀, T₁, T₂]/(F)) ⊆ ℙ²_R`

is the scheme the examples of models of genus zero curves are written in: `T₁T₂ - πT₀²` for
[Stacks, Tag 0CA0] and `T₁² + T₂² - πT₀²` for [Stacks, Tag 0CDL]. This file builds it once, for an
arbitrary homogeneous `F`, with its closed immersion into `ℙ²_R` and its structure morphism to
`Spec R`, and reads off its homogeneous ideal and its standard affine charts.

## Main definitions

* `DCAG.Models.PlaneCurveModel.scheme`: the scheme `Proj (R[T₀, T₁, T₂]/(F))`.
* `DCAG.Models.PlaneCurveModel.embedding`: its closed immersion into `ℙ²_R`.
* `DCAG.Models.PlaneCurveModel.toSpec`: its structure morphism to `Spec R`.
* `DCAG.Models.PlaneCurveModel.chart`: the chart `V(F) ∩ D₊(Tⱼ)`.

## Main results

* `DCAG.Models.PlaneCurveModel.iSup_chart_eq_top`: the three charts cover `V(F)`.
* The structure morphism is proper and locally of finite presentation.

## Implementation notes

The grading of the quotient is `DCAG.HomogeneousIdeal.quotientGrading`, the grading for which
the saturation formula of [Stacks, Tag 0BXK] is available
(`AlgebraicGeometry.ProjectiveSpectrum.Proj.idealOfClosedSubscheme_projMap_quotientMk_eq`). The
ideal `(F)` is saturated as soon as one coordinate `Tⱼ` does not divide `F`: if
`Tⱼᴺ · x ∈ (F)` then `F` divides `x`, since `Tⱼ` is prime and `R[T₀, T₁, T₂]` is a unique
factorization domain. The homogeneous ideal being `(F)`, the chart presentations of
`DCAG.ProjectiveChart.chartQuotientEquiv` apply.

## References

* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
* [Stacks Project, Tag 0CA0](https://stacks.math.columbia.edu/tag/0CA0)
* [Stacks Project, Tag 0CDL](https://stacks.math.columbia.edu/tag/0CDL)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial
open AlgebraicGeometry.ProjectiveSpectrum.Proj (idealOfClosedSubscheme)

universe u

namespace DCAG.Models.PlaneCurveModel

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R) {d : ℕ} (hF : F.IsHomogeneous d)

/-- The homogeneous ideal `(F)` of `R[T₀, T₁, T₂]`. -/
def equationIdeal : HomogeneousIdeal (homogeneousSubmodule (Fin 3) R) where
  toSubmodule := Ideal.span {F}
  is_homogeneous' := Ideal.homogeneous_span _ _ <| by
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    exact ⟨d, hx ▸ (mem_homogeneousSubmodule d F).2 hF⟩

/-- The underlying ideal of `equationIdeal F hF` is `Ideal.span {F}`. -/
theorem toIdeal_equationIdeal : (equationIdeal F hF).toIdeal = Ideal.span {F} := rfl

/-- The grading by total degree of the homogeneous coordinate ring `R[T₀, T₁, T₂]/(F)`. -/
abbrev grading : ℕ → AddSubgroup (MvPolynomial (Fin 3) R ⧸ (equationIdeal F hF).toIdeal) :=
  DCAG.HomogeneousIdeal.quotientGrading (equationIdeal F hF)

/-- **The plane curve `V(F) = Proj (R[T₀, T₁, T₂]/(F))`.** -/
abbrev scheme : Scheme.{u} := Proj (grading F hF)

/-- The closed immersion `V(F) ⟶ ℙ²_R` induced by the quotient map. -/
def embedding : scheme F hF ⟶ Proj (homogeneousSubmodule (Fin 3) R) :=
  Proj.map (DCAG.HomogeneousIdeal.quotientMk (equationIdeal F hF))
    (Proj.irrelevant_le_map_of_surjective _
      (DCAG.HomogeneousIdeal.surjective_quotientMk _))

/-- The embedding `V(F) ⟶ ℙ²_R` is a closed immersion. -/
instance isClosedImmersion_embedding : IsClosedImmersion (embedding F hF) :=
  Proj.isClosedImmersion_map_quotientMk _

/-- The structure morphism `V(F) ⟶ Spec R`: the embedding into `ℙ²_R` followed by the structure
morphism of `ℙ²_R`. -/
def toSpec : scheme F hF ⟶ Spec (CommRingCat.of R) :=
  embedding F hF ≫ DCAG.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff R 2

/-- The plane curve `V(F)` is proper over `R`. -/
instance isProper_toSpec : IsProper (toSpec F hF) := by
  have := DCAG.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff R 2
  unfold toSpec
  infer_instance

variable [IsDomain R] [UniqueFactorizationMonoid R] [IsNoetherianRing R]

/-- The chart `V(F) ∩ D₊(Tₖ)` of the plane curve. -/
abbrev chart (k : Fin 3) : (scheme F hF).Opens :=
  DCAG.ProjectiveChart.subschemeChart (embedding F hF) k

omit [IsDomain R] [UniqueFactorizationMonoid R] [IsNoetherianRing R] in
/-- The chart `V(F) ∩ D₊(Tₖ)` is an affine open of `V(F)`. -/
theorem isAffineOpen_chart (k : Fin 3) : IsAffineOpen (chart F hF k) :=
  DCAG.ProjectiveChart.isAffineOpen_subschemeChart (embedding F hF) k

omit [IsDomain R] [UniqueFactorizationMonoid R] [IsNoetherianRing R] in
/-- The three charts `V(F) ∩ D₊(Tₖ)` cover `V(F)`. -/
theorem iSup_chart_eq_top : ⨆ k : Fin 3, chart F hF k = ⊤ :=
  DCAG.ProjectiveChart.iSup_subschemeChart_eq_top (embedding F hF)

omit [IsDomain R] [UniqueFactorizationMonoid R] [IsNoetherianRing R] in
include hF in
/-- The equation `F` is homogeneous of degree `d • 1`. -/
theorem mem_homogeneousSubmodule_smul_one :
    F ∈ homogeneousSubmodule (Fin 3) R (d • 1) := by
  rwa [smul_eq_mul, mul_one, mem_homogeneousSubmodule]

end DCAG.Models.PlaneCurveModel

end
