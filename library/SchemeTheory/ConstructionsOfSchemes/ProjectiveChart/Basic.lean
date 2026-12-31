/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveChart/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Away

/-!
# The standard charts of projective space are affine spaces

The standard opens `D₊(Tᵢ)` cover `Proj R[T₀, …, Tₙ]`, and each is an affine `n`-space.  The
ring `R[T₀, …, Tₙ]_{(Tᵢ)}` is a polynomial ring in the fractions `Tₖ / Tᵢ`, `k ≠ i`.

## Main definitions

* `DCAG.ProjectiveChart.degreeZeroEquiv`: the degree-zero part of the polynomial ring is `R`.
* `DCAG.ProjectiveChart.chartRingEquiv`: the isomorphism `R[Y₁, …, Yₙ] ≅ R[T₀, …, Tₙ]_{(Tᵢ)}`.
* `DCAG.ProjectiveChart.sectionsChartEquiv`: the same for the sections over `D₊(Tᵢ)`.
* `DCAG.ProjectiveChart.chartIsoAffineSpace`: the isomorphism of `D₊(Tᵢ)` with affine `n`-space.

## Main results

* `DCAG.ProjectiveChart.iSup_basicOpen_X_eq_top`: the standard opens cover `Proj R[T₀, …, Tₙ]`.

## References

* [Stacks Project, Tag 01NG](https://stacks.math.columbia.edu/tag/01NG)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.ProjectiveChart

universe u

variable (R : Type u) [CommRing R]

/-- The variables have degree one. -/
theorem X_mem_degree_one {n : ℕ} (k : Fin (n + 1)) :
    MvPolynomial.X k ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 1 := by
  simpa only [MvPolynomial.mem_homogeneousSubmodule] using
    (MvPolynomial.isHomogeneous_X R k)

/-- The isomorphism of the degree-zero part of `R[T₀, …, Tₙ]` with `R`. -/
noncomputable def degreeZeroEquiv (n : ℕ) :
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0) ≃+* R where
  toFun x := MvPolynomial.eval (fun _ ↦ 0) x.1
  invFun z := ⟨MvPolynomial.C z,
    (MvPolynomial.mem_homogeneousSubmodule 0 (MvPolynomial.C z)).2
      (MvPolynomial.isHomogeneous_C (Fin (n + 1)) z)⟩
  left_inv x := by
    apply Subtype.ext
    have hx : x.1.totalDegree = 0 :=
      (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin (n + 1))).2 x.2
    rw [(MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp hx]
    simp [MvPolynomial.constantCoeff_eq]
  right_inv z := by
    change MvPolynomial.eval (fun _ ↦ 0) (MvPolynomial.C z) = z
    simp
  map_mul' x y := by simp
  map_add' x y := by simp

/-- The isomorphism `degreeZeroEquiv` is evaluation at the origin. -/
theorem degreeZeroEquiv_apply {n : ℕ}
    (x : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0) :
    degreeZeroEquiv R n x = MvPolynomial.eval (fun _ ↦ 0) x.1 := rfl

/-- A polynomial of degree zero is the constant `degreeZeroEquiv R n x`. -/
theorem coe_eq_C_degreeZeroEquiv {n : ℕ}
    (x : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0) :
    (x : MvPolynomial (Fin (n + 1)) R) = MvPolynomial.C (degreeZeroEquiv R n x) := by
  have hx : x.1.totalDegree = 0 :=
    (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin (n + 1))).2 x.2
  rw [(MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp hx]
  simp [degreeZeroEquiv_apply, MvPolynomial.constantCoeff_eq]

/-- The degree-zero part of the polynomial ring `R[T₀, …, Tₙ]`. -/
abbrev Deg0 (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0

/-- The ring `R[T₀, …, Tₙ]_{(Tᵢ)}`. -/
abbrev ChartRing (n : ℕ) (i : Fin (n + 1)) :=
  HomogeneousLocalization.Away
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)

/-- The fraction `Tₖ / Tᵢ` in `R[T₀, …, Tₙ]_{(Tᵢ)}`. -/
noncomputable def ratio {n : ℕ} (i k : Fin (n + 1)) : ChartRing R n i :=
  HomogeneousLocalization.Away.isLocalizationElem
    (X_mem_degree_one R i) (X_mem_degree_one R k)

/-- The map of algebras to `R[T₀, …, Tₙ]_{(Tᵢ)}` that sends `Yⱼ` to `T_{i.succAbove j} / Tᵢ`. -/
noncomputable def chartHom {n : ℕ} (i : Fin (n + 1)) :
    MvPolynomial (Fin n) (Deg0 R n) →ₐ[Deg0 R n] ChartRing R n i :=
  MvPolynomial.aeval (fun j ↦ ratio R i (i.succAbove j))

/-- The fraction `Tᵢ / Tᵢ` is `1`. -/
theorem ratio_self {n : ℕ} (i : Fin (n + 1)) : ratio R i i = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_one]
  simp only [ratio, HomogeneousLocalization.Away.isLocalizationElem,
    pow_one, HomogeneousLocalization.Away.val_mk]
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_self' (M := Submonoid.powers
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R))
    (S := Localization.Away (MvPolynomial.X i))
    (x := ⟨MvPolynomial.X i, ⟨1, pow_one _⟩⟩)

/-- The fraction `Tₖ / Tᵢ` is `1` for `k = i`, and the image of `Yⱼ` for `k = i.succAbove j`. -/
theorem ratio_eq {n : ℕ} (i k : Fin (n + 1)) :
    ratio R i k =
      (finSuccEquiv' i k).elim 1 (fun j ↦ chartHom R i (MvPolynomial.X j)) := by
  cases h : finSuccEquiv' i k with
  | none =>
      have hk : k = i := ((finSuccEquiv'_eq_none).mp h).symm
      subst k
      simp [ratio_self]
  | some j =>
      have hk : k = i.succAbove j := by
        apply (finSuccEquiv'_eq_some).mp
        simp [h]
      subst k
      simp [chartHom]

/-- The ring map `R[T₀, …, Tₙ] → R[Y₁, …, Yₙ]` that sets `Tᵢ = 1`, with coefficients in the
degree-zero part. -/
noncomputable def dehomPolynomial {n : ℕ} (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) R →+* MvPolynomial (Fin n) (Deg0 R n) :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.C : Deg0 R n →+* MvPolynomial (Fin n) (Deg0 R n)).comp
      (degreeZeroEquiv R n).symm.toRingHom)
    (fun k ↦ (finSuccEquiv' i k).elim 1 MvPolynomial.X)

/-- The map `dehomPolynomial R i` sends `Tᵢ` to a unit. -/
theorem dehomPolynomial_X_self {n : ℕ} (i : Fin (n + 1)) :
    IsUnit (dehomPolynomial R i (MvPolynomial.X i)) := by
  simp [dehomPolynomial, finSuccEquiv']

/-- The ring map on `R[T₀, …, Tₙ]_{(Tᵢ)}` that sets `Tᵢ = 1`.  It is the inverse of `chartHom`. -/
noncomputable def dehom {n : ℕ} (i : Fin (n + 1)) :
    ChartRing R n i →+* MvPolynomial (Fin n) (Deg0 R n) :=
  (IsLocalization.Away.lift
    (R := MvPolynomial (Fin (n + 1)) R)
    (S := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R))
    (P := MvPolynomial (Fin n) (Deg0 R n))
    (x := (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R))
    (g := dehomPolynomial R i) (dehomPolynomial_X_self R i)).comp
    (algebraMap (ChartRing R n i) (Localization.Away
      (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)))

/-- The value of `chartHom R i` on the monomial with the exponents `ai`, read in the variables other
than the one of index `i`. -/
private theorem chartHom_prod_pow {n : ℕ} (i : Fin (n + 1)) (ai : Fin (n + 1) → ℕ) :
    chartHom R i (∏ k : Fin (n + 1), ((finSuccEquiv' i k).elim 1 MvPolynomial.X) ^ ai k)
      = ∏ k : Fin (n + 1), ratio R i k ^ ai k := by
  simp only [map_prod, map_pow]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [ratio_eq R i k]
  rcases finSuccEquiv' i k with _ | j <;> simp

/-- The map `chartHom` is surjective. -/
theorem chartHom_surjective {n : ℕ} (i : Fin (n + 1)) :
    Function.Surjective (chartHom R i) := by
  classical
  rw [← AlgHom.range_eq_top]
  apply top_unique
  rw [← HomogeneousLocalization.Away.adjoin_mk_prod_pow_eq_top
    (X_mem_degree_one R i) (Fin (n + 1))
    (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)
    (DCAG.AlgebraicGeometry.ProjPolyChart.adjoin_range_X_eq_top R n) (fun _ ↦ 1)
    (X_mem_degree_one R)]
  apply Algebra.adjoin_le_iff.mpr
  rintro z ⟨a, ai, hai, hle, rfl⟩
  refine ⟨∏ k : Fin (n + 1), ((finSuccEquiv' i k).elim 1 MvPolynomial.X) ^ ai k, ?_⟩
  change chartHom R i _ = _
  rw [chartHom_prod_pow]
  have hai' : ∑ k : Fin (n + 1), ai k = a := by simpa using hai
  apply HomogeneousLocalization.val_injective
  rw [← HomogeneousLocalization.algebraMap_apply]
  rw [map_prod (algebraMap (ChartRing R n i)
      (Localization.Away (MvPolynomial.X i)))
    (fun k ↦ ratio R i k ^ ai k) Finset.univ]
  simp only [map_pow, HomogeneousLocalization.algebraMap_apply, ratio,
    HomogeneousLocalization.Away.isLocalizationElem,
    HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_prod]
  congr 1
  · simp
  · apply Subtype.ext
    simp [Finset.prod_pow_eq_pow_sum, hai']

/-- The map `dehom` is a left inverse of `chartHom`. -/
theorem dehom_comp_chartHom {n : ℕ} (i : Fin (n + 1)) :
    (dehom R i).comp (chartHom R i).toRingHom = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change dehom R i (chartHom R i (MvPolynomial.C r)) = MvPolynomial.C r
    rw [show (chartHom R i) (MvPolynomial.C r)
        = algebraMap (Deg0 R n) (ChartRing R n i) r from MvPolynomial.aeval_C _ _]
    dsimp only [dehom, RingHom.coe_comp, Function.comp_apply]
    rw [HomogeneousLocalization.algebraMap_eq]
    change (IsLocalization.Away.lift (x := MvPolynomial.X i)
      (g := dehomPolynomial R i) (dehomPolynomial_X_self R i))
      (Localization.mk r.1 (1 : Submonoid.powers (MvPolynomial.X i)))
      = MvPolynomial.C r
    rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
    change dehomPolynomial R i r.1 = MvPolynomial.C r
    rw [coe_eq_C_degreeZeroEquiv R r]
    simp only [dehomPolynomial, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      RingEquiv.symm_apply_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  · intro j
    change dehom R i (chartHom R i (MvPolynomial.X j)) = MvPolynomial.X j
    rw [show (chartHom R i) (MvPolynomial.X j) = ratio R i (i.succAbove j) from
      MvPolynomial.aeval_X _ _]
    simp [dehom, dehomPolynomial, ratio, HomogeneousLocalization.algebraMap_apply,
      IsLocalization.Away.lift, IsLocalization.lift_mk', IsUnit.liftRight_apply,
      Localization.mk_eq_mk']

/-- The map `chartHom` is injective. -/
theorem chartHom_injective {n : ℕ} (i : Fin (n + 1)) :
    Function.Injective (chartHom R i) := by
  refine Function.LeftInverse.injective (g := dehom R i) fun x ↦ ?_
  exact DFunLike.congr_fun (dehom_comp_chartHom R i) x

/-- The map `chartHom` is bijective. -/
theorem chartHom_bijective {n : ℕ} (i : Fin (n + 1)) :
    Function.Bijective (chartHom R i) :=
  ⟨chartHom_injective R i, chartHom_surjective R i⟩

/-- The isomorphism of `R[T₀, …, Tₙ]_{(Tᵢ)}` with a polynomial ring over the degree-zero part of
`R[T₀, …, Tₙ]`. -/
noncomputable def chartRingEquivDeg0 {n : ℕ} (i : Fin (n + 1)) :
    MvPolynomial (Fin n) (Deg0 R n) ≃+* ChartRing R n i :=
  RingEquiv.ofBijective (chartHom R i).toRingHom (chartHom_bijective R i)

/-- The isomorphism `R[Y₁, …, Yₙ] ≅ R[T₀, …, Tₙ]_{(Tᵢ)}`. -/
noncomputable def chartRingEquiv {n : ℕ} (i : Fin (n + 1)) :
    MvPolynomial (Fin n) R ≃+* ChartRing R n i :=
  (MvPolynomial.mapEquiv (Fin n) (degreeZeroEquiv R n).symm).trans
    (chartRingEquivDeg0 R i)

/-- The isomorphism of `R[Y₁, …, Yₙ]` with the sections of `Proj R[T₀, …, Tₙ]` over `D₊(Tᵢ)`. -/
noncomputable def sectionsChartEquiv (R : Type u) [CommRing R] {n : ℕ} (i : Fin (n + 1)) :
    MvPolynomial (Fin n) R ≃+*
      Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R),
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
          (MvPolynomial.X i)) :=
  (chartRingEquiv R i).trans
    (Proj.basicOpenIsoAway (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (MvPolynomial.X i) (X_mem_degree_one R i)
      (by lia)).commRingCatIsoToRingEquiv

/-- The standard opens `D₊(Tᵢ)` cover `Proj R[T₀, …, Tₙ]`. -/
@[stacks 01NG "standard-open covering"]
theorem iSup_basicOpen_X_eq_top (n : ℕ) :
    (⨆ i : Fin (n + 1),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (MvPolynomial.X i)) = ⊤ := by
  classical
  exact Proj.iSup_basicOpen_eq_top' _ _ (fun i ↦ ⟨1, MvPolynomial.isHomogeneous_X R i⟩)
    (DCAG.AlgebraicGeometry.ProjPolyChart.adjoin_range_X_eq_top R n)

/-- The isomorphism of `D₊(Tᵢ)` with affine `n`-space over `R`, for an index type equivalent to
`Fin n`. -/
noncomputable def chartIsoAffineSpace (n : ℕ) (i : Fin (n + 1)) {ι : Type u}
    (e : ι ≃ Fin n) :
    (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (MvPolynomial.X i)).toScheme ≅ AffineSpace ι (Spec (.of R)) :=
  (Proj.basicOpenIsoSpec
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)
      (X_mem_degree_one R i) (by lia)).trans
    ((Scheme.Spec.mapIso
        ((MvPolynomial.renameEquiv R e).toRingEquiv.trans
          (chartRingEquiv R i)).toCommRingCatIso.op).trans
      (AffineSpace.SpecIso ι (.of R)).symm)

end DCAG.ProjectiveChart
