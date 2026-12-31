/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Properties
public import SchemeTheory.Schemes.SpecRestriction.Defs
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Restriction of functions along a morphism from the spectrum of a ring

## Main results

* `AlgebraicGeometry.Scheme.Hom.appLE_comp_appSpec`: compatibility with an endomorphism of `X` that
  induces an endomorphism of $\mathrm{Spec}(A)$.

## Tags

affine scheme, global sections
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X : Scheme.{u}} {A : CommRingCat.{u}}

/-- For an affine open subscheme `W` that contains the image of $\mathrm{Spec}(A)$, the restriction
of functions from `W` to $\mathrm{Spec}(A)$ induces the given morphism. -/
@[reassoc]
theorem specMap_appSpec_fromSpec (j : Spec A ⟶ X) {W : X.Opens} (hW : IsAffineOpen W)
    (h : ⊤ ≤ j ⁻¹ᵁ W) : Spec.map (j.appSpec W h) ≫ hW.fromSpec = j := by
  rw [appSpec, Spec.map_comp, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec j hW (isAffineOpen_top _) h, IsAffineOpen.fromSpec_top,
    isoSpec_Spec_inv, ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

/-- If the endomorphism `τ` of `X` maps `W` to itself and restricts to the endomorphism of
$\mathrm{Spec}(A)$ given by `ρ`, then the pullback of functions to $\mathrm{Spec}(A)$ intertwines
the pullback by `τ` with `ρ`. -/
@[reassoc]
theorem appLE_comp_appSpec (j : Spec A ⟶ X) {W : X.Opens} (h : ⊤ ≤ j ⁻¹ᵁ W) {τ : X ⟶ X}
    {ρ : A ⟶ A} (hτ : Spec.map ρ ≫ j = j ≫ τ) (hW : W ≤ τ ⁻¹ᵁ W) :
    τ.appLE W W hW ≫ j.appSpec W h = j.appSpec W h ≫ ρ := by
  have h1 : τ.appLE W W hW ≫ j.appLE W ⊤ h = j.appLE W ⊤ h ≫ (Spec.map ρ).appTop := by
    rw [appTop, app_eq_appLE]
    exact (appLE_comp_appLE ..).trans (.trans (by simp only [hτ]) (appLE_comp_appLE ..).symm)
  rw [appSpec, reassoc_of% h1, ΓSpecIso_naturality, Category.assoc]

/-- The value of a function on `W` in `A`, restricted to the inverse image of an open subscheme `D`
of `W`, is the pullback of its restriction to `D`. -/
@[reassoc]
theorem appSpec_comp_map (j : Spec A ⟶ X) {D W : X.Opens} (h : ⊤ ≤ j ⁻¹ᵁ W) (hD : D ≤ W) :
    j.appSpec W h ≫ (ΓSpecIso A).inv ≫ (Spec A).presheaf.map (homOfLE le_top).op =
      X.presheaf.map (homOfLE hD).op ≫ j.app D := by
  rw [appSpec, Category.assoc, Iso.hom_inv_id_assoc, app_eq_appLE]
  exact (appLE_map ..).trans (map_appLE ..).symm

/-- An open subscheme whose inverse image is $\mathrm{Spec}(A)$ contains the image. -/
theorem opensRange_le_of_top_le_preimage (j : Spec A ⟶ X) [IsOpenImmersion j] {W : X.Opens}
    (h : ⊤ ≤ j ⁻¹ᵁ W) : j.opensRange ≤ W := by
  rintro _ ⟨x, rfl⟩
  exact h (x := x) trivial

/-- If `X` lies over $\mathrm{Spec}(B)$ and `j` is the morphism over $\mathrm{Spec}(B)$ given by
`φ`, then the pullback of functions from `W` to $\mathrm{Spec}(A)$ is compatible with the
homomorphisms from `B`. -/
theorem appLE_comp_appSpec_eq (j : Spec A ⟶ X) {W : X.Opens} (h : ⊤ ≤ j ⁻¹ᵁ W)
    {B : CommRingCat.{u}} (p : X ⟶ Spec B) {φ : B ⟶ A} (hφ : j ≫ p = Spec.map φ) :
    ((ΓSpecIso B).inv ≫ p.appLE ⊤ W le_top) ≫ j.appSpec W h = φ := by
  have h1 : p.appLE ⊤ W le_top ≫ j.appLE W ⊤ h = (Spec.map φ).appTop := by
    rw [appTop, app_eq_appLE]
    exact (appLE_comp_appLE ..).trans (by simp only [hφ]; rfl)
  rw [appSpec, Category.assoc, reassoc_of% h1, ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

section IsIntegral

variable [IsIntegral X] [Nontrivial A] (j : Spec A ⟶ X) [IsOpenImmersion j] {W : X.Opens}
  (h : ⊤ ≤ j ⁻¹ᵁ W)

/-- For an integral scheme `X` and an open immersion `j`, a function on `W` is determined by its
pullback to $\mathrm{Spec}(A)$. -/
theorem appSpec_injective : Function.Injective (j.appSpec W h) := by
  have hD := opensRange_le_of_top_le_preimage j h
  have : Nonempty j.opensRange := ⟨⟨_, ⟨Classical.arbitrary _, rfl⟩⟩⟩
  have : IsIso (j.app j.opensRange) := j.isIso_app _ le_rfl
  intro s t hst
  refine map_injective_of_isIntegral X (homOfLE hD)
    ((ConcreteCategory.bijective_of_isIso (j.app j.opensRange)).1 ?_)
  have h1 (s) := congr($(appSpec_comp_map j h hD) s)
  simp only [CommRingCat.comp_apply] at h1
  rw [← h1, ← h1, hst]

/-- For an integral scheme `X`, an open immersion `j` and an affine `W`, every element of `A` is a
quotient of two functions on `W`. -/
theorem exists_mul_mem_range_appSpec (hW : IsAffineOpen W) (a : A) :
    ∃ b ∈ (j.appSpec W h).hom.range, b ≠ 0 ∧ a * b ∈ (j.appSpec W h).hom.range := by
  have hj := opensRange_le_of_top_le_preimage j h
  let x : Spec A := Classical.arbitrary _
  obtain ⟨f, hf, hxf⟩ := hW.exists_basicOpen_le (V := j.opensRange) ⟨j x, x, rfl⟩ (hj ⟨x, rfl⟩)
  have hD : X.basicOpen f ≤ W := X.basicOpen_le f
  have : IsIso (j.app (X.basicOpen f)) := j.isIso_app _ hf
  have : Nonempty (j ⁻¹ᵁ X.basicOpen f) := ⟨⟨x, hxf⟩⟩
  have : IsDomain A := (affine_isIntegral_iff A).1 (isIntegral_of_isOpenImmersion j)
  have := hW.isLocalization_basicOpen f
  let q : A ⟶ Γ(Spec A, j ⁻¹ᵁ X.basicOpen f) :=
    (ΓSpecIso A).inv ≫ (Spec A).presheaf.map (homOfLE le_top).op
  have hq : Function.Injective q := by
    intro b c hbc
    simp only [q, CommRingCat.comp_apply] at hbc
    exact (ConcreteCategory.bijective_of_isIso (ΓSpecIso A).inv).1
      (map_injective_of_isIntegral _ (homOfLE le_top) hbc)
  have h1 (s) : q (j.appSpec W h s) =
      j.app (X.basicOpen f) (algebraMap Γ(X, W) Γ(X, X.basicOpen f) s) :=
    congr($(appSpec_comp_map j h hD) s)
  obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso (j.app (X.basicOpen f))).2 (q a)
  obtain ⟨n, s, hs⟩ := IsLocalization.Away.surj f c
  refine ⟨j.appSpec W h (f ^ n), ⟨_, rfl⟩, fun h0 ↦ ?_, s, hq ?_⟩
  · have h2 := h1 (f ^ n)
    rw [h0, map_zero] at h2
    have h3 := ((IsLocalization.Away.algebraMap_isUnit
      (S := Γ(X, X.basicOpen f)) f).pow n).map (j.app (X.basicOpen f)).hom
    rw [← map_pow] at h3
    exact not_isUnit_zero (h2 ▸ h3)
  · rw [map_mul, ← hc]
    exact (h1 s).trans (by rw [← hs, map_mul, h1, map_pow, map_pow,
      map_pow])

end IsIntegral

end AlgebraicGeometry.Scheme.Hom
