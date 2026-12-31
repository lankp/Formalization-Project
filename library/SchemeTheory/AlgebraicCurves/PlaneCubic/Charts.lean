/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/WeierstrassCubicCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, texts, proofs, imports.
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import SchemeTheory.AlgebraicCurves.PlaneCubic.Points

/-!
# The two standard charts of a plane Weierstrass cubic

Let $E \subset \mathbf{P}^2_R$ be the plane cubic of a Weierstrass equation over a commutative ring
$R$. There is no condition on the discriminant.

* $D_+(z)$ is the spectrum of $R[x, y]/(y^2 + a_1xy + a_3y - x^3 - a_2x^2 - a_4x - a_6)$, Mathlib's
  `WeierstrassCurve.Affine.CoordinateRing`.
* $D_+(y)$ is the spectrum of $R[X, Z]/(Z + a_1XZ + a_3Z^2 - X^3 - a_2X^2Z - a_4XZ^2 - a_6Z^3)$ with
  $X = x / y$ and $Z = z / y$.

## Main definitions

* `WeierstrassCurve.PlaneCubic.ChartYRing`: the coordinate ring of $D_+(y)$, as $R[Z][X]$ modulo a
  monic cubic; `WeierstrassCurve.PlaneCubic.chartYPowerBasis` is its basis $1, X, X^2$ over $R[Z]$.
* `WeierstrassCurve.PlaneCubic.chartZEquiv`, `WeierstrassCurve.PlaneCubic.chartYEquiv`: the
  isomorphisms of the degree-zero localizations of $R[x, y, z]/(F)$ at $z$ and $y$ with these rings.
* `WeierstrassCurve.PlaneCubic.chartZ`, `WeierstrassCurve.PlaneCubic.chartY`: the open immersions of
  the charts.

## Main results

* `WeierstrassCurve.PlaneCubic.opensRange_chartZ`, `WeierstrassCurve.PlaneCubic.opensRange_chartY`:
  the images of the charts are $D_+(z)$ and $D_+(y)$.
* `WeierstrassCurve.PlaneCubic.basicOpen_two_sup_basicOpen_one`: the two charts cover $E$.

## References

* [Stacks Project, Tag 072S](https://stacks.math.columbia.edu/tag/072S)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

universe u

/-- The constants of `R[x, y]/(f)` are the classes of the constant polynomials. -/
theorem WeierstrassCurve.Affine.CoordinateRing.algebraMap_apply {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) (a : R) :
    algebraMap R W.toAffine.CoordinateRing a =
      AdjoinRoot.mk W.toAffine.polynomial (Polynomial.C (Polynomial.C a)) := by
  rw [IsScalarTower.algebraMap_apply R (Polynomial R) W.toAffine.CoordinateRing,
    AdjoinRoot.algebraMap_eq, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply,
    AdjoinRoot.of, RingHom.comp_apply]

namespace WeierstrassCurve.PlaneCubic

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-! ### The affine chart `D₊(z)` -/

/-- The dehomogenization `R[x, y, z]/(F) → R[x, y]/(f)` at `z`: `x ↦ x`, `y ↦ y`, `z ↦ 1`. -/
def toAffineRing : CoordinateRing W →+* W.toAffine.CoordinateRing :=
  lift W (algebraMap R _) ![AdjoinRoot.mk _ (Polynomial.C Polynomial.X),
    AdjoinRoot.mk _ Polynomial.X, 1] <| by
    have h := AdjoinRoot.eval₂_root W.toAffine.polynomial
    conv at h => enter [1, 3]; rw [Affine.polynomial]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, map_add, map_mul,
      map_pow] at h
    simp only [Matrix.cons_val, Affine.CoordinateRing.algebraMap_apply, AdjoinRoot.mk_X,
      AdjoinRoot.mk_C]
    linear_combination h

/-- The dehomogenization at `z` sends `z` to `1`. -/
theorem toAffineRing_coord_two : toAffineRing W (coord W 2) = 1 := by
  simp [toAffineRing, lift_mk]

/-- The rehomogenization `R[x, y]/(f) → R[x, y, z]/(F)_{(z)}`: `x ↦ x / z`, `y ↦ y / z`. -/
def ofAffineRing : W.toAffine.CoordinateRing →+* Away (grading W) (coord W 2) :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (awayConst W 2) (awayCoord W 2 0)) (awayCoord W 2 1) <|
    by
    have h := awayCoord_equation W 2
    rw [awayCoord_self] at h
    simp only [WeierstrassCurve.Affine.polynomial, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      Polynomial.coe_eval₂RingHom]
    linear_combination h

/-- The rehomogenization sends the coordinates to the affine coordinates of `D₊(z)`. -/
theorem ofAffineRing_toAffineRing_coord (j : Fin 3) :
    ofAffineRing W (toAffineRing W (coord W j)) = awayCoord W 2 j := by
  fin_cases j
  · simp [toAffineRing, lift_mk, ofAffineRing]
  · simp [toAffineRing, lift_mk, ofAffineRing]
  · simp [toAffineRing, lift_mk, awayCoord_self]

/-- The rehomogenization sends constants to constants. -/
theorem ofAffineRing_algebraMap (a : R) :
    ofAffineRing W (algebraMap R _ a) = awayConst W 2 a := by
  simp [Affine.CoordinateRing.algebraMap_apply, ofAffineRing]

/-- **The chart `D₊(z)`.** The degree-zero localization `R[x, y, z]/(F)_{(z)}` is the affine
coordinate ring `R[x, y]/(f)` of `W`, by `p / zᵏ ↦ p(x, y, 1)`. -/
def chartZEquiv : Away (grading W) (coord W 2) ≃+* W.toAffine.CoordinateRing :=
  RingEquiv.ofBijective (awayLift W (toAffineRing W) 2 (toAffineRing_coord_two W)) <|
    awayLift_bijective W _ 2 _ (ofAffineRing W) (ofAffineRing_toAffineRing_coord W)
      (fun a ↦ by simpa [toAffineRing, lift_mk] using ofAffineRing_algebraMap W a)
      fun s ↦ by
      have : (awayLift W (toAffineRing W) 2 (toAffineRing_coord_two W)).comp
          (ofAffineRing W) = RingHom.id _ := by
        refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun a ↦ ?_) ?_) ?_
        · simp only [RingHom.comp_apply, AdjoinRoot.of, ofAffineRing, AdjoinRoot.lift_mk,
            Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom, awayLift_awayConst]
          simp [toAffineRing, lift_mk, Affine.CoordinateRing.algebraMap_apply]
        · simp only [RingHom.comp_apply, AdjoinRoot.of, ofAffineRing, AdjoinRoot.lift_mk,
            Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom,
            awayLift_awayCoord]
          simp [toAffineRing, lift_mk]
        · simp only [RingHom.comp_apply, ofAffineRing, AdjoinRoot.lift_root,
            awayLift_awayCoord]
          simp [toAffineRing, lift_mk]
      exact congr($this s)

/-! ### The chart `D₊(y)` -/

/-- The equation `X³ + a₂ZX² + (a₄Z² - a₁Z)X - (Z + a₃Z² - a₆Z³)` of the chart `D₊(y)`, monic in
`X`, as a polynomial in `X` over `R[Z]`. It is minus the dehomogenization `F(X, 1, Z)` of the
Weierstrass cubic, with `X = x / y` and `Z = z / y`. -/
def chartYPolynomial : Polynomial (Polynomial R) :=
  Polynomial.X ^ 3 + Polynomial.C (Polynomial.C W.a₂ * Polynomial.X) * Polynomial.X ^ 2 +
    Polynomial.C (Polynomial.C W.a₄ * Polynomial.X ^ 2 - Polynomial.C W.a₁ * Polynomial.X) *
      Polynomial.X -
    Polynomial.C (Polynomial.X + Polynomial.C W.a₃ * Polynomial.X ^ 2 -
      Polynomial.C W.a₆ * Polynomial.X ^ 3)

/-- The equation of the chart `D₊(y)` is monic of degree three in `X`. -/
theorem monic_chartYPolynomial : (chartYPolynomial W).Monic := by
  have : chartYPolynomial W = Polynomial.X ^ 3 +
      (Polynomial.C (Polynomial.C W.a₂ * Polynomial.X) * Polynomial.X ^ 2 +
        Polynomial.C (Polynomial.C W.a₄ * Polynomial.X ^ 2 - Polynomial.C W.a₁ * Polynomial.X) *
          Polynomial.X -
        Polynomial.C (Polynomial.X + Polynomial.C W.a₃ * Polynomial.X ^ 2 -
          Polynomial.C W.a₆ * Polynomial.X ^ 3)) := by
    rw [chartYPolynomial]; ring
  rw [this]
  refine Polynomial.monic_X_pow_add
    ((Polynomial.degree_le_of_natDegree_le (n := 2) (by compute_degree)).trans_lt ?_)
  exact_mod_cast Nat.lt_succ_self 2

/-- The coordinate ring `R[X, Z]/(Z + a₁XZ + a₃Z² - X³ - a₂X²Z - a₄XZ² - a₆Z³)` of the chart
`D₊(y)`, presented as `R[Z][X]` modulo the monic cubic
`chartYPolynomial`; reducible for its structure of algebra. -/
abbrev ChartYRing : Type u := AdjoinRoot (chartYPolynomial W)

/-- The affine coordinate `X = x / y` of the chart `D₊(y)`. -/
def chartYX : ChartYRing W := AdjoinRoot.root _

/-- The affine coordinate `Z = z / y` of the chart `D₊(y)`. -/
def chartYZ : ChartYRing W := AdjoinRoot.of _ Polynomial.X

/-- The constants of the chart `D₊(y)` are the classes of the constant polynomials. -/
theorem algebraMap_chartYRing (a : R) :
    algebraMap R (ChartYRing W) a = AdjoinRoot.of _ (Polynomial.C a) := by
  rw [IsScalarTower.algebraMap_apply R (Polynomial R) (ChartYRing W), AdjoinRoot.algebraMap_eq,
    Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]

/-- The equation of the chart `D₊(y)`: `Z + a₁XZ + a₃Z² - X³ - a₂X²Z - a₄XZ² - a₆Z³ = 0`. -/
theorem chartY_equation :
    chartYZ W + algebraMap R _ W.a₁ * chartYX W * chartYZ W +
        algebraMap R _ W.a₃ * chartYZ W ^ 2 -
      (chartYX W ^ 3 + algebraMap R _ W.a₂ * chartYX W ^ 2 * chartYZ W +
        algebraMap R _ W.a₄ * chartYX W * chartYZ W ^ 2 +
        algebraMap R _ W.a₆ * chartYZ W ^ 3) = 0 := by
  have h := AdjoinRoot.eval₂_root (chartYPolynomial W)
  conv at h => enter [1, 3]; rw [chartYPolynomial]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, map_add, map_sub, map_mul,
    map_pow] at h
  simp only [algebraMap_chartYRing, chartYX, chartYZ]
  linear_combination -h

/-- The dehomogenization `R[x, y, z]/(F) → R[X, Z]/(F(X, 1, Z))` at `y`: `x ↦ X`, `y ↦ 1`,
`z ↦ Z`. -/
def toChartYRing : CoordinateRing W →+* ChartYRing W :=
  lift W (algebraMap R _) ![chartYX W, 1, chartYZ W] <| by
    simp only [Matrix.cons_val]
    linear_combination chartY_equation W

/-- The dehomogenization at `y` sends `y` to `1`. -/
theorem toChartYRing_coord_one : toChartYRing W (coord W 1) = 1 := by
  simp [toChartYRing, lift_mk]

/-- The rehomogenization `R[X, Z]/(F(X, 1, Z)) → R[x, y, z]/(F)_{(y)}`: `X ↦ x / y`,
`Z ↦ z / y`. -/
def ofChartYRing : ChartYRing W →+* Away (grading W) (coord W 1) :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (awayConst W 1) (awayCoord W 1 2)) (awayCoord W 1 0) <|
    by
    have h := awayCoord_equation W 1
    rw [awayCoord_self] at h
    simp only [chartYPolynomial, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      Polynomial.coe_eval₂RingHom]
    linear_combination -h

/-- The rehomogenization sends the coordinates to the affine coordinates of `D₊(y)`. -/
theorem ofChartYRing_toChartYRing_coord (j : Fin 3) :
    ofChartYRing W (toChartYRing W (coord W j)) = awayCoord W 1 j := by
  fin_cases j
  · simp [toChartYRing, lift_mk, ofChartYRing, chartYX]
  · simp [toChartYRing, lift_mk, awayCoord_self]
  · simp [toChartYRing, lift_mk, ofChartYRing, chartYZ]

/-- The rehomogenization at `y` sends constants to constants. -/
theorem ofChartYRing_algebraMap (a : R) :
    ofChartYRing W (algebraMap R _ a) = awayConst W 1 a := by
  simp [algebraMap_chartYRing, ofChartYRing]

/-- **The chart `D₊(y)`.** The degree-zero localization `R[x, y, z]/(F)_{(y)}` is the coordinate
ring `R[X, Z]/(F(X, 1, Z))` of the chart at infinity, by `p / yᵏ ↦ p(X, 1, Z)`. -/
def chartYEquiv : Away (grading W) (coord W 1) ≃+* ChartYRing W :=
  RingEquiv.ofBijective (awayLift W (toChartYRing W) 1 (toChartYRing_coord_one W)) <|
    awayLift_bijective W _ 1 _ (ofChartYRing W) (ofChartYRing_toChartYRing_coord W)
      (fun a ↦ by simpa [toChartYRing, lift_mk] using ofChartYRing_algebraMap W a)
      fun s ↦ by
      have : (awayLift W (toChartYRing W) 1 (toChartYRing_coord_one W)).comp
          (ofChartYRing W) = RingHom.id _ := by
        refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun a ↦ ?_) ?_) ?_
        · simp only [RingHom.comp_apply, ofChartYRing, AdjoinRoot.lift_of,
            Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom, awayLift_awayConst]
          simp [toChartYRing, lift_mk, algebraMap_chartYRing]
        · simp only [RingHom.comp_apply, ofChartYRing, AdjoinRoot.lift_of,
            Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom, awayLift_awayCoord]
          simp [toChartYRing, lift_mk, chartYZ]
        · simp only [RingHom.comp_apply, ofChartYRing, AdjoinRoot.lift_root,
            awayLift_awayCoord]
          simp [toChartYRing, lift_mk, chartYX]
      exact congr($this s)

/-- The power basis `{1, X, X²}` of the coordinate ring of the chart `D₊(y)` over `R[Z]`. -/
def chartYPowerBasis : PowerBasis (Polynomial R) (ChartYRing W) :=
  AdjoinRoot.powerBasis' (monic_chartYPolynomial W)

/-- The coordinate ring of the chart `D₊(y)` is a free `R[Z]`-module. -/
instance instFreePolynomialChartYRing : Module.Free (Polynomial R) (ChartYRing W) :=
  .of_basis (chartYPowerBasis W).basis

/-- The coordinate ring of the chart `D₊(y)` is a free `R`-module. -/
instance instFreeChartYRing : Module.Free R (ChartYRing W) := .trans (S := Polynomial R)

/-! ### The charts as open immersions -/

/-- The constants of `R[x, y, z]/(F)` are the classes of the constant polynomials. -/
theorem algebraMap_apply (a : R) :
    algebraMap R (CoordinateRing W) a = Ideal.Quotient.mk _ (MvPolynomial.C a) := rfl

/-- The open immersion `Spec R[x, y]/(f) ⟶ E` of the affine chart `D₊(z)`. -/
def chartZ : Spec (CommRingCat.of W.toAffine.CoordinateRing) ⟶ planeCubic W :=
  point W (toAffineRing W) (map_irrelevant_eq_top_of_isUnit W _ 2
    (by rw [toAffineRing_coord_two]; exact isUnit_one))

/-- The open immersion `Spec R[X, Z]/(F(X, 1, Z)) ⟶ E` of the chart `D₊(y)` at infinity. -/
def chartY : Spec (CommRingCat.of (ChartYRing W)) ⟶ planeCubic W :=
  point W (toChartYRing W) (map_irrelevant_eq_top_of_isUnit W _ 1
    (by rw [toChartYRing_coord_one]; exact isUnit_one))

/-- The chart `D₊(z)` is the chart `awayι W 2`, read through `chartZEquiv`. -/
theorem chartZ_eq_awayι :
    chartZ W = Spec.map (chartZEquiv W).toCommRingCatIso.hom ≫ awayι W 2 :=
  point_eq_awayι W _ 2 (toAffineRing_coord_two W) _

/-- The chart `D₊(y)` is the chart `awayι W 1`, read through `chartYEquiv`. -/
theorem chartY_eq_awayι :
    chartY W = Spec.map (chartYEquiv W).toCommRingCatIso.hom ≫ awayι W 1 :=
  point_eq_awayι W _ 1 (toChartYRing_coord_one W) _

/-- The chart `chartZ W` is an open immersion. -/
instance instIsOpenImmersionChartZ : IsOpenImmersion (chartZ W) := by
  rw [chartZ_eq_awayι]; infer_instance

/-- The chart `chartY W` is an open immersion. -/
instance instIsOpenImmersionChartY : IsOpenImmersion (chartY W) := by
  rw [chartY_eq_awayι]; infer_instance

/-- The image of the chart `chartZ W` is `D₊(z)`. -/
theorem opensRange_chartZ : (chartZ W).opensRange = basicOpen W (coord W 2) := by
  simp only [chartZ_eq_awayι, Scheme.Hom.opensRange_comp_of_isIso, opensRange_awayι]

/-- The image of the chart `chartY W` is `D₊(y)`. -/
theorem opensRange_chartY : (chartY W).opensRange = basicOpen W (coord W 1) := by
  simp only [chartY_eq_awayι, Scheme.Hom.opensRange_comp_of_isIso, opensRange_awayι]

/-- A point of `E` with values in `S` whose coordinates restrict to the structure map on `R` lies
over `Spec S ⟶ Spec R`. -/
private theorem point_planeCubicToSpec_of_algebraMap {S : Type u} [CommRing S] [Algebra R S]
    (κ : CoordinateRing W →+* S)
    (hκ : (HomogeneousIdeal.irrelevant (grading W)).toIdeal.map κ = ⊤)
    (h : ∀ a : R, κ (algebraMap R _ a) = algebraMap R S a) :
    point W κ hκ ≫ planeCubicToSpec W = Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
  rw [point_planeCubicToSpec]
  congr 2
  exact RingHom.ext h

/-- The chart `D₊(z)` lies over `Spec R`. -/
theorem chartZ_planeCubicToSpec :
    chartZ W ≫ planeCubicToSpec W = Spec.map (CommRingCat.ofHom (algebraMap R _)) :=
  point_planeCubicToSpec_of_algebraMap W _ _ fun a ↦ by
    simp [algebraMap_apply, toAffineRing, lift_mk]

/-- The chart `D₊(y)` lies over `Spec R`. -/
theorem chartY_planeCubicToSpec :
    chartY W ≫ planeCubicToSpec W = Spec.map (CommRingCat.ofHom (algebraMap R _)) :=
  point_planeCubicToSpec_of_algebraMap W _ _ fun a ↦ by
    simp [algebraMap_apply, toChartYRing, lift_mk]

/-! ### The two charts cover the plane cubic -/

/-- The homogeneous Weierstrass equation in `R[x, y, z]/(F)`. -/
theorem coord_equation :
    coord W 2 * coord W 1 ^ 2 + algebraMap R _ W.a₁ * coord W 0 * coord W 1 * coord W 2 +
        algebraMap R _ W.a₃ * coord W 1 * coord W 2 ^ 2 -
      (coord W 0 ^ 3 + algebraMap R _ W.a₂ * coord W 0 ^ 2 * coord W 2 +
        algebraMap R _ W.a₄ * coord W 0 * coord W 2 ^ 2 +
        algebraMap R _ W.a₆ * coord W 2 ^ 3) = 0 := by
  have h0 : Ideal.Quotient.mk (homogeneousIdeal W).toIdeal W.toProjective.polynomial = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [← h0]
  simp only [WeierstrassCurve.Projective.polynomial, map_sub, map_add, map_mul, map_pow,
    algebraMap_apply]
  ring

/-- The homogeneous coordinate ring is generated over its degree-zero part by `x`, `y`, `z`. -/
theorem adjoin_range_coord : Algebra.adjoin (grading W 0) (Set.range (coord W)) = ⊤ := by
  rw [eq_top_iff]
  rintro a -
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction P using MvPolynomial.induction_on with
  | C r => exact Subalgebra.algebraMap_mem _ (toGradingZero W r)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- A prime ideal containing `z` contains `x`, when `z y² + a₁xyz + a₃yz² = x³ + a₂x²z + a₄xz² +
a₆z³`. -/
private theorem mem_of_weierstrass_equation {A : Type*} [CommRing A] (I : Ideal A) [I.IsPrime]
    (x y z a₁ a₂ a₃ a₄ a₆ : A)
    (h : z * y ^ 2 + a₁ * x * y * z + a₃ * y * z ^ 2 -
      (x ^ 3 + a₂ * x ^ 2 * z + a₄ * x * z ^ 2 + a₆ * z ^ 3) = 0) (hz : z ∈ I) : x ∈ I := by
  refine Ideal.IsPrime.mem_of_pow_mem ‹_› 3 ?_
  have : x ^ 3 = z * (y ^ 2 + a₁ * x * y + a₃ * y * z - a₂ * x ^ 2 - a₄ * x * z - a₆ * z ^ 2) := by
    linear_combination -h
  rw [this]
  exact Ideal.mul_mem_right _ _ hz

/-- At a point of the plane cubic where `z` vanishes, `x` vanishes too. -/
theorem coord_zero_mem_of_coord_two_mem (p : ProjectiveSpectrum (grading W))
    (hz : coord W 2 ∈ p.asHomogeneousIdeal) : coord W 0 ∈ p.asHomogeneousIdeal :=
  have := p.isPrime
  mem_of_weierstrass_equation p.asHomogeneousIdeal.toIdeal _ _ _ _ _ _ _ _
    (coord_equation W) hz

/-- **The charts `D₊(z)` and `D₊(y)` cover the plane cubic.** -/
theorem basicOpen_two_sup_basicOpen_one :
    basicOpen W (coord W 2) ⊔ basicOpen W (coord W 1) = ⊤ := by
  refine eq_top_iff.mpr fun p _ ↦ ?_
  by_contra hp
  simp only [TopologicalSpace.Opens.mem_sup, mem_basicOpen, not_or, not_not] at hp
  have htop : (⨆ i, basicOpen W (coord W i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' (grading W) (coord W) (fun i ↦ ⟨1, coord_mem_grading W i⟩)
      (adjoin_range_coord W)
  have hcov : p ∈ ⨆ i, basicOpen W (coord W i) := by
    rw [htop]; trivial
  rw [TopologicalSpace.Opens.mem_iSup] at hcov
  obtain ⟨i, hi⟩ := hcov
  have hx := coord_zero_mem_of_coord_two_mem W p hp.1
  fin_cases i
  · exact hi hx
  · exact hi hp.2
  · exact hi hp.1

/-- The images of the two charts cover the plane cubic. -/
theorem range_chartZ_union_range_chartY :
    Set.range (chartZ W) ∪ Set.range (chartY W) = Set.univ := by
  rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange, opensRange_chartZ,
    opensRange_chartY, ← TopologicalSpace.Opens.coe_sup, basicOpen_two_sup_basicOpen_one]
  rfl

end WeierstrassCurve.PlaneCubic
