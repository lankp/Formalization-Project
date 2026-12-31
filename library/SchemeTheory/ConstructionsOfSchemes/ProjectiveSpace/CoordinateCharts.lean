/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinateSquare
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceChartRatio.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceModuli.OverBase

/-!
# The coordinates on the standard charts of projective space over a ring

Let `T₀, …, Tₙ` be the coordinates on `ℙⁿ_k`, sections of `𝒪(1)`. The open where `T_i` does not
vanish is affine, and its functions form the polynomial ring over `k` in the ratios `T_l / T_i` with
`l ≠ i`.

## Main results

* `AlgebraicGeometry.isAffineOpen_nvCover_projectiveSpaceCoordSection`: the opens are affine.
* `AlgebraicGeometry.exists_ringEquiv_ratio_projectiveSpaceCoordSection`: their functions.
-/

public section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry DCAG.AlgebraicGeometry.ProjPolyChart
open DCAG.ProjectiveFromSections
open DCAG.ProjectiveSpaceChartRatio DCAG.ProjectiveSpaceModuli

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

/-- The coordinates generate `𝒪(1)`. -/
theorem generatesStalks_projectiveSpaceCoordSection (n : ℕ) (S : Scheme.{u}) :
    GeneratesStalks (projectiveSpaceCoordSection n S) :=
  (universalTupleOver n S).generates

/-- The morphism to `ℙⁿ_S` defined by the coordinates is the identity. -/
theorem toProjectiveSpaceOver_projectiveSpaceCoordSection (n : ℕ) (S : Scheme.{u}) :
    toProjectiveSpaceOver (projectiveSpaceCoordSection n S)
      (generatesStalks_projectiveSpaceCoordSection n S) (projectiveSpaceOver n S ↘ S) = 𝟙 _ := by
  have h : toProjectiveSpaceAtUniverse (projectiveSpaceCoordSection n S)
      (generatesStalks_projectiveSpaceCoordSection n S) =
        projectiveSpaceOver.toIntegralAtUniverse n S := by
    exact (pointsEquiv_symm_mk' ..).symm.trans ((Equiv.symm_apply_eq _).mpr rfl)
  refine pullback.hom_ext ?_ ?_
  · refine (toProjectiveSpaceOver_fst _ _ _).trans ?_
    exact (Category.id_comp _).symm
  · refine (toProjectiveSpaceOver_snd _ _ _).trans (h.trans ?_)
    exact (Category.id_comp _).symm

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The open where `T_i` does not vanish is the standard open of the model `Proj k[T₀, …, Tₙ]`. -/
theorem preimage_basicOpen_polynomialComparison (i : Fin (n + 1)) :
    (DCAG.AlgebraicGeometry.ProjBaseChange.polynomialComparison k n).iso.hom ⁻¹ᵁ
        Proj.basicOpen (polyGrading k n) (MvPolynomial.X i) =
      nvCover (projectiveSpaceCoordSection n (Spec (.of k))) i := by
  have h :=
    ProjectiveSpaceCoordinateSquare.preimage_basicOpen_toProjectiveSpaceAtUniverse
    (projectiveSpaceCoordSection n (Spec (.of k)))
    (generatesStalks_projectiveSpaceCoordSection n (Spec (.of k))) i
  rw [← toPolynomialModel_comp_coordinateProjMap (k := k) _ _
    (projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k)), toPolynomialModel,
    toProjectiveSpaceOver_projectiveSpaceCoordSection, Category.id_comp] at h
  rw [← coordinateProjMap_preimage_basicOpen k n i]
  exact h

/-- The open of `ℙⁿ_k` where a coordinate does not vanish is affine. -/
theorem isAffineOpen_nvCover_projectiveSpaceCoordSection (i : Fin (n + 1)) :
    IsAffineOpen (nvCover (projectiveSpaceCoordSection n (Spec (.of k))) i) := by
  rw [← preimage_basicOpen_polynomialComparison]
  exact (Proj.isAffineOpen_basicOpen _ _ (X_mem_one k n i) Nat.one_pos).preimage_of_isIso _

/-- Let `x : ℙⁿ_k ⟶ Proj k[T₀, …, Tₙ]` be the morphism defined by the coordinates. The pullback of
functions from the standard open `T_i ≠ 0` of `Proj` is bijective. -/
private theorem bijective_chartPullback_projectiveSpaceCoordSection (i : Fin (n + 1)) :
    Function.Bijective (chartPullback (projectiveSpaceCoordSection n (Spec (.of k)))
      (generatesStalks_projectiveSpaceCoordSection n (Spec (.of k)))
        (projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k)) i) := by
  let s := projectiveSpaceCoordSection n (Spec (.of k))
  let hs := generatesStalks_projectiveSpaceCoordSection n (Spec (.of k))
  let f := projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k)
  let g := toPolynomialModel s hs f
  have hg : g = (DCAG.AlgebraicGeometry.ProjBaseChange.polynomialComparison k n).iso.hom := by
    change toPolynomialModel s hs f = _
    rw [toPolynomialModel, toProjectiveSpaceOver_projectiveSpaceCoordSection, Category.id_comp]
  have : IsIso g := hg ▸ inferInstance
  have key : ∀ (U : (projectiveSpaceOver n (Spec (.of k))).Opens)
      (_ : U = g ⁻¹ᵁ Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)) h,
      Function.Bijective (g.appLE (Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)) U h) := by
    rintro _ rfl h
    rw [← Scheme.Hom.app_eq_appLE]
    exact ConcreteCategory.bijective_of_isIso _
  exact (key _ (hg ▸ (preimage_basicOpen_polynomialComparison k n i).symm) _).comp
    ((ConcreteCategory.bijective_of_isIso (Proj.basicOpenIsoAway (polyGrading k n)
      (MvPolynomial.X i) (X_mem_one k n i) Nat.one_pos).hom).comp (chartEquiv k n i).bijective)

/-- **The functions on the standard charts of `ℙⁿ_k`.** The functions on the open where `T_i` does
not vanish form the polynomial ring over `k` in the ratios `T_l / T_i`, `l ≠ i`. -/
theorem exists_ringEquiv_ratio_projectiveSpaceCoordSection (i : Fin (n + 1)) :
    ∃ e : MvPolynomial (Fin n) Γ(Spec (.of k), ⊤) ≃+*
        Γ(projectiveSpaceOver n (Spec (.of k)),
          nvCover (projectiveSpaceCoordSection n (Spec (.of k))) i),
      (∀ c, e (MvPolynomial.C c) =
        (projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k)).appLE ⊤ _ le_top c) ∧
      ∀ j, e (MvPolynomial.X j) =
        ratio (projectiveSpaceCoordSection n (Spec (.of k))) i (i.succAbove j) := by
  let s := projectiveSpaceCoordSection n (Spec (.of k))
  let hs := generatesStalks_projectiveSpaceCoordSection n (Spec (.of k))
  let f := projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k)
  let e₀ : MvPolynomial (Fin n) Γ(Spec (.of k), ⊤) ≃+*
      MvPolynomial {j : Fin (n + 1) // j ≠ i} k :=
    (MvPolynomial.renameEquiv _ (finSuccAboveEquiv i)).toRingEquiv.trans
      (MvPolynomial.mapEquiv _ (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv)
  refine ⟨e₀.trans (RingEquiv.ofBijective _
    (bijective_chartPullback_projectiveSpaceCoordSection k n i)), fun c ↦ ?_, fun j ↦ ?_⟩
  · have h : e₀ (MvPolynomial.C c) = MvPolynomial.C ((Scheme.ΓSpecIso (.of k)).hom c) := by
      simp only [e₀, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
        MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_C, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
      rfl
    change chartPullback s hs f i (e₀ (MvPolynomial.C c)) = _
    rw [h, chartPullback_eq, MvPolynomial.eval₂Hom_C]
    change f.appLE ⊤ _ le_top ((Scheme.ΓSpecIso (.of k)).inv ((Scheme.ΓSpecIso (.of k)).hom c)) = _
    rw [Iso.hom_inv_id_apply]
  · have h : e₀ (MvPolynomial.X j) = MvPolynomial.X (finSuccAboveEquiv i j) := by
      simp [e₀]
    change chartPullback s hs f i (e₀ (MvPolynomial.X j)) = _
    rw [h, chartPullback_eq, MvPolynomial.eval₂Hom_X']
    exact congrArg (ratio s i) (congrArg Subtype.val (finSuccAboveEquiv_apply i j))

end AlgebraicGeometry
