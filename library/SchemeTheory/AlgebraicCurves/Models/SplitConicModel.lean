/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/Models/SplitConicModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Blowup.Defs
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.RegularLocalRing
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.AwayDirectLimit
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.AwayFlatOverBase
public import Preliminaries.CommutativeAlgebra.NodalChart.Regularity
public import Preliminaries.MoreOnAlgebra.Grothendieck.Determinant
public import Preliminaries.MoreOnAlgebra.Grothendieck.PerfectComplex
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import SchemeTheory.AlgebraicCurves.Models.PlaneCurveModelBaseChange
public import SchemeTheory.ChowHomologyAndChernClasses.RelativeProj.Flat
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Smooth
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
public import SchemeTheory.PropertiesOfSchemes.ProjPolyChart.Cover
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.RegularStalk

/-!
# The conic $T_1T_2 = aT_0^2$

Let $R$ be a ring and $a \in R$.  The plane conic
$V(T_1T_2 - aT_0^2) = \operatorname{Proj} R[T_0, T_1, T_2]/(T_1T_2 - aT_0^2)$ has the equations
$Y_0Y_1 = a$ on $D_+(T_0)$ and $Y_1 = aY_0^2$ on $D_+(T_1)$ and on $D_+(T_2)$.

## Main definitions

* `DCAG.Models.GenusZero.conicEquation`: the form $T_1T_2 - aT_0^2$.
* `DCAG.Models.GenusZero.conicScheme`: the conic $V(T_1T_2 - aT_0^2) \subseteq \mathbb{P}^2_R$.

## Main results

* `DCAG.Models.GenusZero.dehomCoeff_conicEquation_zero`,
  `DCAG.Models.GenusZero.dehomCoeff_conicEquation_one`,
  `DCAG.Models.GenusZero.dehomCoeff_conicEquation_two`: the equations of the charts.

## References

* [Stacks Project, Tag 0CA0](https://stacks.math.columbia.edu/tag/0CA0)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u

namespace DCAG.Models.GenusZero

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] (a : R)

/-- The quadratic form `T₁T₂ - aT₀²`. -/
def conicEquation : MvPolynomial (Fin 3) R := X 1 * X 2 - C a * X 0 ^ 2

/-- The form `T₁T₂ - aT₀²` is homogeneous of degree `2`. -/
theorem isHomogeneous_conicEquation : (conicEquation a).IsHomogeneous 2 := by
  refine IsHomogeneous.sub ?_ ?_
  · simpa using (isHomogeneous_X R (1 : Fin 3)).mul (isHomogeneous_X R (2 : Fin 3))
  · simpa using (isHomogeneous_C (Fin 3) a).mul ((isHomogeneous_X R (0 : Fin 3)).pow 2)

/-- The conic `X = V(T₁T₂ - aT₀²) ⊆ ℙ²_R`. -/
abbrev conicScheme : Scheme.{u} :=
  PlaneCurveModel.scheme (conicEquation a) (isHomogeneous_conicEquation a)

/-- The structure morphism `X ⟶ Spec R`. -/
abbrev conicToSpec : conicScheme a ⟶ Spec (CommRingCat.of R) :=
  PlaneCurveModel.toSpec (conicEquation a) (isHomogeneous_conicEquation a)

/-- The image of `T₁T₂ - aT₀²` under a change of coefficients. -/
theorem map_conicEquation {S : Type u} [CommRing S] (φ : R →+* S) :
    MvPolynomial.map φ (conicEquation a) = conicEquation (φ a) := by
  simp [conicEquation]

/-! ### The chart equations -/

/-- The dehomogenization of `T₁T₂ - aT₀²` at `T₀` is the nodal equation `Y₀Y₁ - a`. -/
theorem dehomCoeff_conicEquation_zero :
    DCAG.ProjectiveChart.dehomCoeff R 0 (conicEquation a) = nodalEquation R a := by
  have h0 : finSuccEquiv' (0 : Fin 3) 0 = none := by decide
  have h1 : finSuccEquiv' (0 : Fin 3) 1 = some 0 := by decide
  have h2 : finSuccEquiv' (0 : Fin 3) 2 = some 1 := by decide
  rw [DCAG.ProjectiveChart.dehomCoeff_eq_aeval, conicEquation, nodalEquation_def]
  simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, h0, h1, h2,
    Option.elim_none, Option.elim_some, algebraMap_eq]
  ring

/-- The dehomogenization of `T₁T₂ - aT₀²` at `T₁` is `Y₁ - aY₀²`. -/
theorem dehomCoeff_conicEquation_one :
    DCAG.ProjectiveChart.dehomCoeff R 1 (conicEquation a) = X 1 - C a * X 0 ^ 2 := by
  have h0 : finSuccEquiv' (1 : Fin 3) 0 = some 0 := by decide
  have h1 : finSuccEquiv' (1 : Fin 3) 1 = none := by decide
  have h2 : finSuccEquiv' (1 : Fin 3) 2 = some 1 := by decide
  rw [DCAG.ProjectiveChart.dehomCoeff_eq_aeval, conicEquation]
  simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, h0, h1, h2,
    Option.elim_none, Option.elim_some, algebraMap_eq]
  ring

/-- The dehomogenization of `T₁T₂ - aT₀²` at `T₂` is `Y₁ - aY₀²`. -/
theorem dehomCoeff_conicEquation_two :
    DCAG.ProjectiveChart.dehomCoeff R 2 (conicEquation a) = X 1 - C a * X 0 ^ 2 := by
  have h0 : finSuccEquiv' (2 : Fin 3) 0 = some 0 := by decide
  have h1 : finSuccEquiv' (2 : Fin 3) 1 = some 1 := by decide
  have h2 : finSuccEquiv' (2 : Fin 3) 2 = none := by decide
  rw [DCAG.ProjectiveChart.dehomCoeff_eq_aeval, conicEquation]
  simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, h0, h1, h2,
    Option.elim_none, Option.elim_some, algebraMap_eq]
  ring


end DCAG.Models.GenusZero

end
