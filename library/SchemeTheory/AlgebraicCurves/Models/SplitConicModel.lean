/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/Models/SplitConicModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicCurves.Models.PlaneCurveModelBaseChange
public import Preliminaries.CommutativeAlgebra.NodalChart.Regularity
public import SchemeTheory.ChowHomologyAndChernClasses.RelativeProj.Flat
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.AwayFlatOverBase
public import SchemeTheory.PropertiesOfSchemes.ProjPolyChart.Cover

/-!
# The split conic `T₁T₂ = πT₀²` over a discrete valuation ring

Let `R` be a ring and `a ∈ R`. The plane conic

`V(T₁T₂ - aT₀²) = Proj (R[T₀, T₁, T₂]/(T₁T₂ - aT₀²)) ⊆ ℙ²_R`

is, for `R` a discrete valuation ring and `a = π` a uniformizer, the scheme of
[Stacks, Tag 0CA0]. This file shows that it is regular and flat over `R`, and that its
homogeneous coordinate ring is a domain when `R` is a unique factorization domain and `a ≠ 0`.

## Main definitions

* `DCAG.Models.GenusZero.conicEquation`: the form `T₁T₂ - aT₀²`.
* `DCAG.Models.GenusZero.conicScheme`: the plane conic it cuts out.

## Main results

* `DCAG.Models.GenusZero.prime_conicEquation`: `T₁T₂ - aT₀²` is a prime element of
  `R[T₀, T₁, T₂]`, for `R` a unique factorization domain and `a ≠ 0`.

## Implementation notes

The charts are `R[Y₀, Y₁]/(Y₀Y₁ - π)` on `D₊(T₀)`, which is the nodal chart ring of
`library/Preliminaries/CommutativeAlgebra/NodalChart/Regularity.lean`, and `R[Y₀, Y₁]/(Y₁ - πY₀²)`
on `D₊(T₁)` and
`D₊(T₂)`, where the partial derivative in `Y₁` is a unit. Flatness is torsion-freeness over the
discrete valuation ring: `π` is a nonzerodivisor on `R[T₀, T₁, T₂]/(T₁T₂ - πT₀²)`, because the
equation does not vanish modulo `π`, and so `π` is a nonzerodivisor on every degree-zero
localization.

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

/-- **The conic `X = V(T₁T₂ - aT₀²) ⊆ ℙ²_R`.** -/
abbrev conicScheme : Scheme.{u} :=
  PlaneCurveModel.scheme (conicEquation a) (isHomogeneous_conicEquation a)

/-- The structure morphism `X ⟶ Spec R`. -/
abbrev conicToSpec : conicScheme a ⟶ Spec (CommRingCat.of R) :=
  PlaneCurveModel.toSpec (conicEquation a) (isHomogeneous_conicEquation a)

/-- The ideal `(T₁T₂ - aT₀²)` of `R[T₀, T₁, T₂]`. -/
abbrev conicIdeal : Ideal (MvPolynomial (Fin 3) R) :=
  (PlaneCurveModel.equationIdeal (conicEquation a) (isHomogeneous_conicEquation a)).toIdeal

/-- The image of the coordinate `Tᵢ` in `R[T₀, T₁, T₂]/(T₁T₂ - aT₀²)`. -/
abbrev conicCoord (i : Fin 3) : MvPolynomial (Fin 3) R ⧸ conicIdeal a :=
  Ideal.Quotient.mk (conicIdeal a) (X i)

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

/-! ### The equation is prime -/

section Prime

variable {a} [IsDomain R] [UniqueFactorizationMonoid R]

/-- **`T₁T₂ - aT₀²` is a prime element of `R[T₀, T₁, T₂]`** for `R` a unique factorization domain
and `a ≠ 0`: as a polynomial in `T₂` it is `T₁ · T₂ - aT₀²`, of degree one with coprime
coefficients. -/
theorem prime_conicEquation (ha : a ≠ 0) : Prime (conicEquation a) := by
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
  let e := (renameEquiv R σ).trans (finSuccEquiv R 2)
  have hX0 : (X 0 : MvPolynomial (Fin 2) R) ≠ 0 := X_ne_zero 0
  have hndvd : ¬ (X 0 : MvPolynomial (Fin 2) R) ∣ -(C a * X 1 ^ 2) := by
    rintro ⟨g, hg⟩
    apply ha
    have hev := congrArg (MvPolynomial.eval ![0, 1]) hg
    simpa using hev
  have hrel : IsRelPrime (X 0 : MvPolynomial (Fin 2) R) (-(C a * X 1 ^ 2)) :=
    (MvPolynomial.X_prime (σ := Fin 2) (R := R) (i := 0)).irreducible.isRelPrime_iff_not_dvd.2
      hndvd
  have hirr : Prime
      (Polynomial.C (X 0 : MvPolynomial (Fin 2) R) * Polynomial.X +
        Polynomial.C (-(C a * X 1 ^ 2))) :=
    (UniqueFactorizationMonoid.irreducible_iff_prime
      (α := Polynomial (MvPolynomial (Fin 2) R))).1
      (Polynomial.irreducible_C_mul_X_add_C hX0 hrel)
  have he0 : e (X 0) = Polynomial.C (X 1) := by
    change finSuccEquiv R 2 (rename σ (X 0)) = _
    rw [rename_X, show σ 0 = Fin.succ 1 from rfl, finSuccEquiv_X_succ]
  have he1 : e (X 1) = Polynomial.C (X 0) := by
    change finSuccEquiv R 2 (rename σ (X 1)) = _
    rw [rename_X, show σ 1 = Fin.succ 0 from rfl, finSuccEquiv_X_succ]
  have he2 : e (X 2) = Polynomial.X := by
    change finSuccEquiv R 2 (rename σ (X 2)) = _
    rw [rename_X, show σ 2 = 0 from rfl, finSuccEquiv_X_zero]
  have heC : e (C a) = Polynomial.C (C a) := by
    change finSuccEquiv R 2 (rename σ (C a)) = _
    rw [rename_C]
    simpa using (finSuccEquiv R 2).commutes a
  have key : e (conicEquation a) =
      Polynomial.C (X 0 : MvPolynomial (Fin 2) R) * Polynomial.X +
        Polynomial.C (-(C a * X 1 ^ 2)) := by
    rw [conicEquation, map_sub, map_mul, map_mul, map_pow, he0, he1, he2, heC, map_neg,
      Polynomial.C_mul, Polynomial.C_pow]
    ring
  rw [← MulEquiv.prime_iff e.toMulEquiv, show e.toMulEquiv (conicEquation a) = _ from key]
  exact hirr

/-- The homogeneous coordinate ring `R[T₀, T₁, T₂]/(T₁T₂ - aT₀²)` is a domain. -/
theorem isDomain_conicRing (ha : a ≠ 0) :
    IsDomain (MvPolynomial (Fin 3) R ⧸
      (PlaneCurveModel.equationIdeal (conicEquation a) (isHomogeneous_conicEquation a)).toIdeal) :=
  have : (PlaneCurveModel.equationIdeal (conicEquation a)
      (isHomogeneous_conicEquation a)).toIdeal.IsPrime := by
    rw [PlaneCurveModel.toIdeal_equationIdeal]
    exact (Ideal.span_singleton_prime (prime_conicEquation ha).ne_zero).2 (prime_conicEquation ha)
  Ideal.Quotient.isDomain _

end Prime

/-! ### The charts cover the conic -/

/-- The images of the coordinates span the irrelevant ideal of `R[T₀, T₁, T₂]/(F)`. -/
theorem irrelevant_le_span_mk_X {F : MvPolynomial (Fin 3) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (HomogeneousIdeal.irrelevant (PlaneCurveModel.grading F hF)).toIdeal ≤
      Ideal.span (Set.range fun i : Fin 3 =>
        Ideal.Quotient.mk (PlaneCurveModel.equationIdeal F hF).toIdeal (X i)) := by
  refine (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun i hi x hx => ?_
  obtain ⟨p, hp, rfl⟩ := (DCAG.HomogeneousIdeal.mem_quotientGrading_iff _ x).1 hx
  have hspan := DCAG.AlgebraicGeometry.ProjPolyChart.homogeneous_mem_span_X R 2 hi hp
  have := Ideal.mem_map_of_mem (Ideal.Quotient.mk (PlaneCurveModel.equationIdeal F hF).toIdeal)
    hspan
  rwa [Ideal.map_span, ← Set.range_comp] at this

end DCAG.Models.GenusZero

end
