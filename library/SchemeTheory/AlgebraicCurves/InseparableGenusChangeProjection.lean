/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/InseparableGenusChangeProjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.AdjoinRoot
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveLineDivisorDegree.SpecOrder
public import SchemeTheory.AlgebraicCurves.InseparableGenusChangeExample
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The projection of [Stacks, Tag 0CD1] over `Spec k`, and the function field of `𝐏¹_k`

`library/SchemeTheory/AlgebraicCurves/InseparableGenusChangeExample.lean` constructs the
coordinate projection `f : Z ⟶ 𝐏¹_k` of the example of [Stacks, Tag 0CD1] and pins it down by
the inverse images of the standard opens. Two things that file leaves open are supplied here:
that `f` is a morphism **over `Spec k`**, and the identification of the function field of
`𝐏¹_k = Proj k[S₀, S₁]` with `RatFunc k`, which is the base of the extension of function fields
the example is about.

## Main results

* `DCAG.Curves.InseparableGenus.mapHom_comp_projToSpecCoeff`: a graded homomorphism of
  polynomial rings which fixes the constants induces, on its domain of definition, a morphism of
  projective spectra **over the coefficient ring**.

## Implementation notes

**Over `Spec k`.** The morphism of the example is
`DCAG.AlgebraicGeometry.ProjTwistChain.mapHom` of the substitution `Sⱼ ↦ Tⱼ`, restricted along
the curve, so the compatibility to prove is the one between `mapHom` and
`DCAG.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff`. Both sides are compared on the standard
opens `D₊(ψ g)` that cover the domain of definition, by
`DCAG.AlgebraicGeometry.ProjTwistChain.mapDomain_hom_ext`: there `mapHom` is `Spec` of the map
`A_{(g)} → B_{(ψ g)}` of degree-zero localizations, each structure morphism is `Spec` of the
inclusion of the coefficient ring into one of those localizations, and the identity that remains
is that `ψ` carries a constant to that constant. So the geometric statement reduces to
`MvPolynomial.rename_C`, which is what `coordProjGradedHom_C` records.

The computation of the structure morphism on a chart is
`DCAG.AlgebraicGeometry.ProjBaseChange.awayι_comp_projToSpecCoeff` for the chart of a *variable*;
`awayι_comp_projToSpecCoeff_elem` is the same statement for an arbitrary homogeneous element of
positive degree, which is what the cover of the domain of definition supplies, and its proof is
the same.

**The function field.** `DCAG.Chow.chartFunctionFieldEquiv` computes the function field of an
integral, locally Noetherian scheme carrying a dominant open immersion from `Spec k[T]`; all that
is needed is such a chart on `Proj k[S₀, S₁]`. It is the standard open `D₊(S₀)`, whose chart ring
is a polynomial ring in one variable by `DCAG.ProjectiveChart.chartRingEquiv`, read through
`MvPolynomial.uniqueAlgEquiv` to pass from a one-element index type to `Polynomial`. The chart is
dominant because `Proj` of a polynomial ring over a domain is irreducible
(`DCAG.AlgebraicGeometry.ProjPolyChart.isIntegral_proj`). Local Noetherianness is
`isLocallyNoetherian_proj`, read off the standard affine cover and
`DCAG.ProjectiveChart.isNoetherianRing_sections`; it is a statement about `Proj` of a polynomial
ring in general and is proved here only because its natural home,
`library/SchemeTheory/PropertiesOfSchemes/ProjPolyChart/Cover.lean`, is imported by a dozen files.

## Not done here

The identification of the *extension* of function fields.
`DCAG.Curves.InseparableGenus.curveFunctionField` is the extension `k(x) ⊆ k(x)(y)`,
`y³ = x² + a`, and `projectiveLineFunctionFieldEquiv` identifies its base with the function field
of `𝐏¹_k`; that the embedding of `k(x)` the projection induces on function fields is the one that
calls `x` the coordinate `T₁/T₀` takes three further things, all elsewhere:

* `Z.functionField` computed as `curveFunctionField k a` — the fraction field of the chart
  `k[Y₀, Y₁] ⧸ (Y₀² - Y₁³ + a)` of the curve on `D₊(T₀)` — is
  `DCAG.Curves.InseparableGenus.functionFieldEquivCurveFunctionField`, in
  `library/SchemeTheory/AlgebraicCurves/InseparableGenusChangeFunctionField.lean`;
* dominance of the projection is
  `DCAG.Curves.InseparableGenus.isDominant_planeCubicProjection`, in
  `StacksFrontier/AlgebraicGeometry/Curves/InseparableGenusChangeDominant.lean`, which also names
  the projection and the embedding of `k(x)` it induces;
* the equation `DCAG.Curves.InseparableGenus.projectionRatFuncAlgebra =
  DCAG.Curves.InseparableGenus.chartRatFuncAlgebra` itself, which reads `f` on the sections of
  that chart, is
  `DCAG.Curves.InseparableGenus.projectionRatFuncAlgebra_eq_chartRatFuncAlgebra`, in
  `StacksFrontier/AlgebraicGeometry/Curves/InseparableGenusChangeProjectionEmbedding.lean`.

## References

* [Stacks Project, Tag 0CD1](https://stacks.math.columbia.edu/tag/0CD1)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01NG](https://stacks.math.columbia.edu/tag/01NG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open AlgebraicGeometry.ProjectiveSpectrum.Proj (idealOfClosedSubscheme)
open DCAG.AlgebraicGeometry.ProjPolyChart (polyGrading X_mem_one projToSpecCoeff)
open DCAG.AlgebraicGeometry.ProjShared (mapDomain)
open DCAG.AlgebraicGeometry.ProjTwistChain (mapHom mapAwayHom mapDomain_hom_ext mem_of_mem
  homOfLE_mapHom_assoc basicOpen_le_mapDomain mapHom_preimage_basicOpen)

universe u

namespace DCAG.Curves.InseparableGenus

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### The coefficient ring inside a chart of `Proj` of a polynomial ring -/

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The coefficient ring maps into the degree-zero localization at a homogeneous element, as the
composite of the identification of the coefficient ring with the degree-zero part and the
structure map of the localization. This is
`DCAG.AlgebraicGeometry.ProjPolyChart.coeffToAway` with an arbitrary element in place of a
variable. -/
def coeffToAwayElem (f : MvPolynomial (Fin (n + 1)) R) :
    R →+* Away (polyGrading R n) f :=
  (algebraMap (polyGrading R n 0) (Away (polyGrading R n) f)).comp
    (algebraMap R (polyGrading R n 0))

/-- A constant is homogeneous of degree `0 • d`, the shape `HomogeneousLocalization.Away.mk` asks
for with denominator exponent zero. -/
theorem C_mem_zero_smul (d : ℕ) (r : R) :
    (MvPolynomial.C r : MvPolynomial (Fin (n + 1)) R) ∈ polyGrading R n (0 • d) := by
  simp

/-- On the coefficient ring the chart map is the fraction with denominator `f⁰`. -/
theorem coeffToAwayElem_eq_mk {d : ℕ} {f : MvPolynomial (Fin (n + 1)) R}
    (hf : f ∈ polyGrading R n d) (r : R) :
    coeffToAwayElem R n f r =
      Away.mk (polyGrading R n) hf 0 (MvPolynomial.C r) (C_mem_zero_smul R n d r) := by
  rw [HomogeneousLocalization.ext_iff_val, Away.val_mk]
  have hc : ((algebraMap R (polyGrading R n 0)) r : MvPolynomial (Fin (n + 1)) R) =
      MvPolynomial.C r := by
    rw [SetLike.GradeZero.coe_algebraMap]; simp [MvPolynomial.algebraMap_eq]
  simp only [coeffToAwayElem, RingHom.comp_apply, HomogeneousLocalization.algebraMap_eq]
  rw [show (HomogeneousLocalization.fromZeroRingHom (polyGrading R n)
      (Submonoid.powers f) ((algebraMap R (polyGrading R n 0)) r)).val =
      Localization.mk ((algebraMap R (polyGrading R n 0)) r : MvPolynomial (Fin (n + 1)) R) 1
      from rfl, hc]
  congr 1

/-- **The structure morphism of `Proj R[T₀, …, Tₙ]` on the standard open of a homogeneous element
of positive degree.** It is `Spec` of the inclusion of the coefficient ring. -/
theorem awayι_comp_projToSpecCoeff_elem {d : ℕ} (hd : 0 < d)
    {f : MvPolynomial (Fin (n + 1)) R} (hf : f ∈ polyGrading R n d) :
    AlgebraicGeometry.Proj.awayι (polyGrading R n) f hf hd ≫ projToSpecCoeff R n =
      Spec.map (CommRingCat.ofHom (coeffToAwayElem R n f)) := by
  have hz : ∀ r : R, (GradedRing.projZeroRingHom' (polyGrading R n))
      (algebraMap R (MvPolynomial (Fin (n + 1)) R) r) = algebraMap R (polyGrading R n 0) r :=
    fun r => by
      have h := GradedRing.projZeroRingHom'_apply_coe (polyGrading R n)
        (algebraMap R (polyGrading R n 0) r)
      rwa [SetLike.GradeZero.coe_algebraMap] at h
  have key : (HomogeneousLocalization.fromZeroRingHom (polyGrading R n)
        (Submonoid.powers f)).comp
        ((GradedRing.projZeroRingHom' (polyGrading R n)).comp
          (algebraMap R (MvPolynomial (Fin (n + 1)) R))) = coeffToAwayElem R n f := by
    refine RingHom.ext fun r => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, hz r, coeffToAwayElem, RingHom.comp_apply]
    rfl
  rw [DCAG.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff, ← Category.assoc,
    AlgebraicGeometry.Proj.awayι_toSpecZero, ← Spec.map_comp, ← CommRingCat.ofHom_comp, key]

/-! ### A graded homomorphism fixing the constants is a morphism over the coefficient ring -/

variable {R n}

/-- A graded homomorphism of polynomial rings which fixes the constants commutes with the
inclusions of the coefficient ring into the degree-zero localizations. -/
theorem map_coeffToAwayElem {m n : ℕ} (ψ : polyGrading R m →+*ᵍ polyGrading R n)
    (hψ : ∀ r : R, ψ (MvPolynomial.C r) = MvPolynomial.C r) {d : ℕ}
    {f : MvPolynomial (Fin (m + 1)) R} (hf : f ∈ polyGrading R m d) :
    (Away.map ψ f).comp (coeffToAwayElem R m f) = coeffToAwayElem R n (ψ f) := by
  refine RingHom.ext fun r => ?_
  rw [RingHom.comp_apply, coeffToAwayElem_eq_mk R m hf, Away.map_mk,
    HomogeneousLocalization.ext_iff_val, Away.val_mk,
    coeffToAwayElem_eq_mk R n (mem_of_mem _ _ ψ hf), Away.val_mk, hψ]

/-- **A graded homomorphism of polynomial rings which fixes the constants induces a morphism over
the coefficient ring.** On the standard open of a homogeneous element of positive degree both
sides are `Spec` of a map of degree-zero localizations, and the two agree because a constant goes
to that constant. -/
@[ega "II 2.8.5" "special case"]
theorem mapHom_comp_projToSpecCoeff {m n : ℕ} (ψ : polyGrading R m →+*ᵍ polyGrading R n)
    (hψ : ∀ r : R, ψ (MvPolynomial.C r) = MvPolynomial.C r) :
    mapHom (polyGrading R m) (polyGrading R n) ψ ≫ projToSpecCoeff R m =
      (mapDomain (polyGrading R m) (polyGrading R n) ψ).ι ≫ projToSpecCoeff R n := by
  refine mapDomain_hom_ext _ _ ψ _ _ fun d hd f hf => ?_
  have hψf : (ψ f : MvPolynomial (Fin (n + 1)) R) ∈ polyGrading R n d := ψ.map_mem hf
  have hι : (AlgebraicGeometry.Proj.basicOpen (polyGrading R n) (ψ f)).ι =
      AlgebraicGeometry.Proj.basicOpenToSpec (polyGrading R n) (ψ f) ≫
        AlgebraicGeometry.Proj.awayι (polyGrading R n) (ψ f) hψf hd := by
    rw [AlgebraicGeometry.Proj.awayι,
      ← AlgebraicGeometry.Proj.basicOpenIsoSpec_hom (polyGrading R n) (ψ f) hψf hd,
      Iso.hom_inv_id_assoc]
  have hma : mapAwayHom (polyGrading R m) (polyGrading R n) ψ hd hf =
      AlgebraicGeometry.Proj.basicOpenToSpec (polyGrading R n) (ψ f) ≫
        Spec.map (CommRingCat.ofHom (Away.map ψ f)) ≫
          AlgebraicGeometry.Proj.awayι (polyGrading R m) f hf hd := rfl
  rw [homOfLE_mapHom_assoc (polyGrading R m) (polyGrading R n) ψ hd hf,
    Scheme.homOfLE_ι_assoc, hι, Category.assoc,
    awayι_comp_projToSpecCoeff_elem R n hd hψf, hma, Category.assoc, Category.assoc,
    awayι_comp_projToSpecCoeff_elem R m hd hf, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    map_coeffToAwayElem ψ hψ hf]

end DCAG.Curves.InseparableGenus

end
