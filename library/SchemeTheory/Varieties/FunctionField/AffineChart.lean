/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Schemes.SpecRestriction
public import SchemeTheory.Varieties.FunctionField.AffineChart.Basic
public import SchemeTheory.Varieties.FunctionField.AffineChart.Defs
public import SchemeTheory.Varieties.FunctionField.RegularAt

/-!
# The coordinate ring of an affine chart in the function field

For an open immersion `j` of $\mathrm{Spec}(A)$ into an integral scheme `X`, the ring `A` is a
subring of the function field of `X`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.toFunctionField_appSpec`: on the functions on an open subscheme that
  contains the chart it is the inclusion into the function field.
* `AlgebraicGeometry.Scheme.Hom.functionFieldMap_toFunctionField`: compatibility with an
  automorphism of `X` that induces an automorphism of the chart.
* `AlgebraicGeometry.Scheme.Hom.inv_toFunctionField_mem_regularAt_iff`: the inverse of an element of
  `A` is regular at a point of the chart exactly when the element does not vanish there.

## Tags

function field, affine scheme
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X : Scheme.{u}} {A : CommRingCat.{u}}

section

variable (j : Spec A ⟶ X)

theorem map_comp_appSpec {V W : X.Opens} (hV : ⊤ ≤ j ⁻¹ᵁ V) (hVW : V ≤ W) :
    X.presheaf.map (homOfLE hVW).op ≫ j.appSpec V hV =
      j.appSpec W (hV.trans (j.preimage_mono hVW)) := by
  rw [appSpec, appSpec, map_appLE_assoc]

/-- The inverse image of the open set where a function is invertible is the basic open set of its
value in `A`. -/
theorem preimage_basicOpen_eq {W : X.Opens} (h : ⊤ ≤ j ⁻¹ᵁ W) (s : Γ(X, W)) :
    j ⁻¹ᵁ X.basicOpen s = PrimeSpectrum.basicOpen (j.appSpec W h s) := by
  refine .trans ?_ (basicOpen_eq_of_affine' (j.appLE W ⊤ h s))
  rw [basicOpen_appLE, top_inf_eq]

end

variable [IsIntegral X] [Nontrivial A] (j : Spec A ⟶ X) [IsOpenImmersion j]

/-- The function field of `X` contains the functions on an open subscheme `W` that contains the
chart; this is compatible with their values in `A`. -/
@[simp]
theorem toFunctionField_appSpec {W : X.Opens} [Nonempty W] (h : ⊤ ≤ j ⁻¹ᵁ W) (s : Γ(X, W)) :
    j.toFunctionField (j.appSpec W h s) = X.germToFunctionField W s := by
  have hW := j.opensRange_le_of_top_le_preimage h
  have h1 := congr($(j.map_comp_appSpec j.top_le_preimage_opensRange hW) s)
  have h2 (t : Γ(X, j.opensRange)) : j.toFunctionField
      (j.appSpec _ j.top_le_preimage_opensRange t) = X.germToFunctionField j.opensRange t :=
    congr($(IsIso.hom_inv_id_assoc (j.appSpec _ j.top_le_preimage_opensRange)
      (X.germToFunctionField j.opensRange)) t)
  exact (congrArg _ h1).symm.trans ((h2 _).trans (X.presheaf.germ_res_apply _ _ _ s))

theorem exists_germToFunctionField_eq (a : A) : ∃ s : Γ(X, j.opensRange),
    j.appSpec _ j.top_le_preimage_opensRange s = a ∧
      X.germToFunctionField j.opensRange s = j.toFunctionField a := by
  obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (j.appSpec j.opensRange j.top_le_preimage_opensRange)).2 a
  exact ⟨s, rfl, (j.toFunctionField_appSpec _ s).symm⟩

theorem toFunctionField_injective : Function.Injective j.toFunctionField := by
  intro a b h
  obtain ⟨s, rfl, hs⟩ := j.exists_germToFunctionField_eq a
  obtain ⟨t, rfl, ht⟩ := j.exists_germToFunctionField_eq b
  rw [← hs, ← ht] at h
  rw [X.germToFunctionField_injective _ h]

/-- The elements of `A` are regular at the points of the chart. -/
theorem toFunctionField_mem_regularAt (a : A) {x : X} (hx : x ∈ j.opensRange) :
    j.toFunctionField a ∈ X.regularAt x := by
  obtain ⟨s, -, hs⟩ := j.exists_germToFunctionField_eq a
  exact hs ▸ germToFunctionField_mem_regularAt hx s

/-- The inverse of an element `a` of `A` is regular at a point of the chart exactly when `a` does
not vanish at the point. -/
theorem inv_toFunctionField_mem_regularAt_iff {a : A} (ha : a ≠ 0) (x : Spec A) :
    (j.toFunctionField a)⁻¹ ∈ X.regularAt (j x) ↔ x ∈ PrimeSpectrum.basicOpen a := by
  obtain ⟨s, rfl, hs⟩ := j.exists_germToFunctionField_eq a
  rw [← j.preimage_basicOpen_eq]
  refine .trans ?_
    (mem_basicOpen_iff_inv_mem_regularAt (V := j.opensRange) (x := j x) ⟨x, rfl⟩ s).symm
  rw [hs]
  exact (and_iff_right ((map_ne_zero_iff _ j.toFunctionField_injective).2 ha)).symm

/-- If the automorphism `τ` of `X` restricts to the endomorphism of $\mathrm{Spec}(A)$ given by `ρ`,
then on `A` the automorphism of the function field given by `τ` is `ρ`. -/
theorem functionFieldMap_toFunctionField {τ : X ⟶ X} [IsDominant τ] {ρ : A ⟶ A}
    (hτ : Spec.map ρ ≫ j = j ≫ τ) (a : A) :
    τ.functionFieldMap (j.toFunctionField a) = j.toFunctionField (ρ a) := by
  have hle : j.opensRange ≤ τ ⁻¹ᵁ j.opensRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨Spec.map ρ x, congr($hτ x)⟩
  obtain ⟨s, rfl, hs⟩ := j.exists_germToFunctionField_eq a
  rw [← hs, functionFieldMap_germToFunctionField τ hle, ← j.toFunctionField_appSpec
    j.top_le_preimage_opensRange]
  exact congrArg _ congr($(j.appLE_comp_appSpec j.top_le_preimage_opensRange hτ hle) s)

end AlgebraicGeometry.Scheme.Hom
