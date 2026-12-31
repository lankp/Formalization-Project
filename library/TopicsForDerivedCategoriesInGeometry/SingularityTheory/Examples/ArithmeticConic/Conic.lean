/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import SchemeTheory.AlgebraicCurves.Models.SplitConicCohomology
public import SchemeTheory.AlgebraicCurves.Models.SplitConicLocal
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.ArithmeticConic.Defs
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.ArithmeticConic.RegularLocus

/-!
# The conic `xy = 25z²` over `ℤ[√-3]`

Let `R = ℤ[√-3]` and let `f : Y ⟶ Spec R` be the conic `Y = Proj (R[x, y, z]/(xy - 25z²))`.  It is
proper, flat and Gorenstein.  Its fibre over `(5)` is the pair of lines `xy = 0` over the field with
`25` elements, and `Y` is singular at the point `x = y = 0` of this fibre.  Its fibre over the
singular point `𝔭₂` of `Spec R` is the regular conic `xy + z² = 0` over the field with two elements,
although `Y` is regular at no point over `𝔭₂`.

In AxiomMath's notation `Y` is `DCAG.Models.GenusZero.conicScheme (25 : R)`, with coordinates
`T₁ = x`, `T₂ = y` and `T₀ = z`; its properness is
`DCAG.Models.PlaneCurveModel.isProper_toSpec`.

## Main results

* `DCAG.Examples.ArithmeticConic.isIso_constants_and_isZero_cohomology_conic`,
  `…isIso_constants_and_isZero_cohomology_conic_field`: the cohomology of the structure sheaf of
  `Y` and of its base changes to fields.
* `DCAG.Examples.ArithmeticConic.isPullback_conic_five`: the fibre over `(5)`.
* `DCAG.Examples.ArithmeticConic.isPullback_conic_primeTwo`: the fibre over `𝔭₂`.
* `DCAG.Examples.ArithmeticConic.exists_stalk_conic_over_five`: the singular point of `Y`
  over `(5)`.
* `DCAG.Examples.ArithmeticConic.not_isRegularLocalRing_stalk_conic_over_primeTwo`: `Y` is
  regular at no point over `𝔭₂`.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Example 8.5.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial DCAG.Models.GenusZero

universe u

namespace DCAG.Examples.ArithmeticConic

instance : IsDomain BaseRing.{u} := (ULift.ringEquiv : BaseRing ≃+* ℤ√(-3)).toMulEquiv.isDomain _

instance : IsNoetherianRing BaseRing.{u} :=
  have := isNoetherianRing_of_surjective _ _ _ toZsqrtd_surjective
  isNoetherianRing_of_ringEquiv (ℤ√(-3)) ULift.ringEquiv.symm

/-! ### The conic -/

/-- The conic is proper over `Spec R`. -/
theorem isProper_conicMap : IsProper conicMap.{u} := inferInstance

/-- The conic is flat over `Spec R`. -/
theorem flat_conicMap : Flat conicMap.{u} := flat_conicToSpec_of_isNoetherianRing _

/-- The conic is a Gorenstein morphism to `Spec R`. -/
theorem isGorenstein_conicMap : conicMap.{u}.IsGorenstein
    fun y ↦ (isGorenstein_fiber_conicToSpec _ y).toIsLocallyNoetherian :=
  isGorenstein_conicToSpec _

/-- **The fibres of the conic.**  Let `φ : R ⟶ k` be a ring homomorphism.  The base change of the
conic along `φ` is the conic with coefficient `φ(25)`. -/
theorem exists_isPullback_conicMap {k : Type u} [CommRing k] (φ : BaseRing.{u} →+* k) {b : k}
    (hb : φ 25 = b) : ∃ g : conicScheme b ⟶ conicOverBase,
      IsPullback g (conicToSpec b) conicMap (Spec.map (CommRingCat.ofHom φ)) :=
  hb ▸ exists_isPullback_conicToSpec _ φ

/-! ### The cohomology of the structure sheaf -/

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the cohomology of `𝒪_Y`: `R ⟶ Γ(Y, 𝒪_Y)` is an
isomorphism, and `H^q(Y, 𝒪_Y) = 0` for `q > 0`.

Source statement: "$R\to H^0(Y,\mathcal{O}_Y)$ is an isomorphism, and $H^j(Y,\mathcal{O}_Y)=0$ for
all $j>0$." -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(cohomology)"]
theorem isIso_constants_and_isZero_cohomology_conic :
    IsIso ((Scheme.ΓSpecIso (.of BaseRing.{u})).inv ≫ conicMap.appTop) ∧
      ∀ q, 0 < q → Limits.IsZero (((DCAG.Cohomology.sectionsFunctor conicOverBase.{u}
        ⊤).rightDerived q).obj (SheafOfModules.unit conicOverBase.{u}.ringCatSheaf)) :=
  ⟨isIso_constants_conicToSpec _, fun _ ↦ isZero_rightDerived_sections_conicScheme _⟩

/-- **The cohomology of the structure sheaf of a base change to a field.**  Let `Spec L ⟶ Spec R` be
a morphism from the spectrum of a field, given by `φ`.  The base change `Y_L` of `Y`, the conic with
coefficient `φ(25)` (`exists_isPullback_conicMap`), satisfies `L ≅ Γ(Y_L, 𝒪)` and `H^q(Y_L, 𝒪) = 0`
for `q > 0`. -/
theorem isIso_constants_and_isZero_cohomology_conic_field {L : Type u} [Field L]
    (φ : BaseRing.{u} →+* L) :
    IsIso ((Scheme.ΓSpecIso (.of L)).inv ≫ (conicToSpec (φ 25)).appTop) ∧
      ∀ q, 0 < q → Limits.IsZero (((DCAG.Cohomology.sectionsFunctor (conicScheme (φ 25))
        ⊤).rightDerived q).obj (SheafOfModules.unit (conicScheme (φ 25)).ringCatSheaf)) :=
  ⟨isIso_constants_conicToSpec _, fun _ ↦ isZero_rightDerived_sections_conicScheme _⟩

/-! ### The fibre over `(5)` -/

/-- The ideal `(5)` of the base ring corresponds to the ideal `(5)` of `ℤ[√-3]` under the
isomorphism that changes the universe. -/
theorem span_five_eq_comap : Ideal.span {(5 : BaseRing.{u})} =
    (Ideal.span {(5 : ℤ√(-3))}).comap (ULift.ringEquiv : BaseRing ≃+* ℤ√(-3)) := by
  rw [← RingEquiv.symm_symm (ULift.ringEquiv : BaseRing ≃+* ℤ√(-3)), Ideal.comap_symm,
    Ideal.map_span, Set.image_singleton, map_ofNat]

/-- The ideal `(5)` of `BaseRing` is maximal. -/
instance instIsMaximalSpanFiveBaseRing : (Ideal.span {(5 : BaseRing.{u})}).IsMaximal :=
  span_five_eq_comap ▸ Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the fibre over `(5)` is the pair of lines
`xy = 0` over the residue field `R/(5)`, which has `25` elements.

Source statement: "the fiber of $f$ over $(5)$ is the pair of lines $xy=0$ over $\mathbb{F}_{25}$."
-/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(fibre over 5)"]
theorem isPullback_conic_five :
    Nat.card (BaseRing.{u} ⧸ Ideal.span {(5 : BaseRing.{u})}) = 25 ∧
    conicEquation (0 : BaseRing.{u} ⧸ Ideal.span {(5 : BaseRing.{u})}) = X 1 * X 2 ∧
    ∃ g : conicScheme (0 : BaseRing.{u} ⧸ Ideal.span {(5 : BaseRing.{u})}) ⟶ conicOverBase,
      IsPullback g (conicToSpec 0) conicMap
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))) := by
  refine ⟨?_, by simp [conicEquation], exists_isPullback_conicMap _ ?_⟩
  · rw [← natCard_quotient_span_five]
    refine Nat.card_congr
      (Ideal.quotientEquiv _ _ (ULift.ringEquiv : BaseRing ≃+* ℤ√(-3)) ?_).toEquiv
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  · exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨5, by norm_num⟩)

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the singular point over `(5)`. The open `z ≠ 0`
of the conic `Y` is the spectrum of `R[x, y]/(xy - 25)` over `Spec R`.  Its point `v` with ideal
`(5, x, y)` lies over `(5)` and is the point `x = y = 0` of the fibre; its local ring is
`R[x, y]_{(5, x, y)}/(xy - 25)`.  The ring `R[x, y]_{(5, x, y)}` is regular, `xy - 25` lies in the
square of its maximal ideal, and `Y` is not regular at `v`.

Source statement: "Let $v$ be its point $x=y=0$. On the affine open $z\neq 0$, $Y$ is
$\operatorname{Spec}(R[x,y]/(xy-25))$. Hence,
$\mathcal{O}_{Y,v} \cong R[x,y]_{(5,x,y)}/ (xy-25)$.
Note that $(xy-25)$ lies in the square of the maximal ideal of $R[x,y]_{(5,x,y)}$. Since
$R[x,y]_{(5,x,y)}$ is a localization of $R_{(5)}[x,y]$, it is a regular local ring [...]. Hence,
[...] $Y$ is not regular at $v$." -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(singular point over 5)"]
theorem exists_stalk_conic_over_five :
    ∃ (j : Spec (.of (MvPolynomial (Fin 2) BaseRing.{u} ⧸ Ideal.span {X 0 * X 1 - 25})) ⟶
        conicOverBase.{u}) (_ : IsOpenImmersion j)
      (q : Spec (.of (MvPolynomial (Fin 2) BaseRing.{u} ⧸ Ideal.span {X 0 * X 1 - 25}))),
      j.opensRange = DCAG.Models.PlaneCurveModel.chart _ (isHomogeneous_conicEquation _) 0 ∧
      j ≫ conicMap = Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk _).comp C)) ∧
      q.asIdeal = (DCAG.nodalOriginIdeal BaseRing.{u} 5).map (Ideal.Quotient.mk _) ∧
      j q ∉ DCAG.Models.PlaneCurveModel.chart _ (isHomogeneous_conicEquation _) 1 ∧
      j q ∉ DCAG.Models.PlaneCurveModel.chart _ (isHomogeneous_conicEquation _) 2 ∧
      (conicMap (j q)).asIdeal = Ideal.span {5} ∧
      Nonempty (conicOverBase.presheaf.stalk (j q) ≃+*
        Localization.AtPrime (DCAG.nodalOriginIdeal BaseRing.{u} 5) ⧸ Ideal.span
          {(algebraMap _ _ (X 0 * X 1 - 25 : MvPolynomial (Fin 2) BaseRing.{u}) :
            Localization.AtPrime (DCAG.nodalOriginIdeal BaseRing.{u} 5))}) ∧
      IsRegularLocalRing (Localization.AtPrime (DCAG.nodalOriginIdeal BaseRing.{u} 5)) ∧
      algebraMap _ (Localization.AtPrime (DCAG.nodalOriginIdeal BaseRing.{u} 5))
          (X 0 * X 1 - 25 : MvPolynomial (Fin 2) BaseRing.{u}) ∈
        IsLocalRing.maximalIdeal
          (Localization.AtPrime (DCAG.nodalOriginIdeal BaseRing.{u} 5)) ^ 2 ∧
      ¬ IsRegularLocalRing (conicOverBase.presheaf.stalk (j q)) := by
  have := isRegularLocalRing_atPrime_span_five.1
  have : IsRegularLocalRing (Localization.AtPrime (Ideal.span {(5 : BaseRing.{u})})) :=
    .of_ringEquiv (Localization.localRingEquiv (Ideal.span {(5 : BaseRing.{u})})
      (Ideal.span {(5 : ℤ√(-3))}) ULift.ringEquiv span_five_eq_comap).symm
  have h := exists_stalk_ringEquiv_and_not_isRegularLocalRing (π := (5 : BaseRing.{u})) le_rfl
  have h25 : (5 : BaseRing.{u}) ^ 2 = 25 := by norm_num
  rw [h25, DCAG.nodalEquation_def, map_ofNat] at h
  exact h

/-! ### The fibre over `𝔭₂` -/

/-- The ideal `𝔭₂ = (2, 1 + √-3)` of `BaseRing` is maximal. -/
instance instIsMaximalBasePrimeTwo : basePrimeTwo.{u}.IsMaximal := by
  rw [basePrimeTwo_eq]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the fibre over `𝔭₂` is the conic `xy + z² = 0`
over the residue field `R/𝔭₂`, which has two elements. It is regular; its charts are the spectra of
`𝔽₂[z]`, `𝔽₂[z]` and `𝔽₂[x, x⁻¹]` (`DCAG.Models.GenusZero.nonempty_chart_iso_spec`).

Source statement: "the fiber of $f$ over $\mathfrak{p}_2$ is the conic $xy+z^2=0$ over
$\mathbb{F}_2$. [...] Hence, it is regular." -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(fibre over 2)"]
theorem isPullback_conic_primeTwo :
    Nat.card (BaseRing.{u} ⧸ basePrimeTwo.{u}) = 2 ∧
    conicEquation (1 : BaseRing.{u} ⧸ basePrimeTwo.{u}) = X 1 * X 2 + X 0 ^ 2 ∧
    (∃ g : conicScheme (1 : BaseRing.{u} ⧸ basePrimeTwo.{u}) ⟶ conicOverBase,
      IsPullback g (conicToSpec 1) conicMap
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)))) ∧
    IsRegular (conicScheme (1 : BaseRing.{u} ⧸ basePrimeTwo.{u})) := by
  have h2 : (2 : BaseRing.{u} ⧸ basePrimeTwo.{u}) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 two_mem_basePrimeTwo
  refine ⟨?_, ?_, exists_isPullback_conicMap _ ?_, ?_⟩
  · rw [← natCard_quotient_primeTwo]
    refine Nat.card_congr
      (Ideal.quotientEquiv _ _ (ULift.ringEquiv : BaseRing ≃+* ℤ√(-3)) ?_).toEquiv
    rw [basePrimeTwo_eq]
    exact (Ideal.map_comap_of_surjective _ (RingEquiv.surjective _) _).symm
  · have h : (2 : MvPolynomial (Fin 3) (BaseRing.{u} ⧸ basePrimeTwo.{u})) = 0 := by
      rw [← map_ofNat C 2, h2, C_0]
    rw [conicEquation, C_1]
    linear_combination -X 0 ^ 2 * h
  · rw [map_ofNat]
    linear_combination 12 * h2
  · let _ := Ideal.Quotient.field basePrimeTwo.{u}
    exact isRegular_conicScheme_of_ne_zero one_ne_zero

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the points over `𝔭₂`. `Y` is regular at no point
over `𝔭₂`: the local ring of `Spec R` at `𝔭₂` would be regular [Stacks, Tag 00OF].

Source statement: "However, $Y$ is not regular at any point $w$ over $\mathfrak{p}_2$." -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(not regular over 2)"]
theorem not_isRegularLocalRing_stalk_conic_over_primeTwo (w : conicOverBase.{u})
    (hw : (conicMap w).asIdeal = basePrimeTwo) :
    ¬ IsRegularLocalRing (conicOverBase.presheaf.stalk w) := by
  intro h
  have := flat_conicMap.{u}
  refine (mem_regularLocus_spec_iff (conicMap w)).1 ?_ hw
  let _ := (conicMap.stalkMap w).hom.toAlgebra
  have : Module.Flat ((Spec (.of BaseRing.{u})).presheaf.stalk (conicMap w))
      (conicOverBase.presheaf.stalk w) := AlgebraicGeometry.Flat.stalkMap conicMap w
  have : IsLocalHom (algebraMap ((Spec (.of BaseRing.{u})).presheaf.stalk (conicMap w))
      (conicOverBase.presheaf.stalk w)) := inferInstanceAs (IsLocalHom (conicMap.stalkMap w).hom)
  exact IsRegularLocalRing.of_flat_of_isLocalHom (conicOverBase.presheaf.stalk w)

end DCAG.Examples.ArithmeticConic
