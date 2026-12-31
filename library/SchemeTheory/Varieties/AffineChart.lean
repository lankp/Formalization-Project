/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Varieties.CanonicalFormsAffine
public import SchemeTheory.Varieties.FunctionField.AffineChart

/-!
# Affine charts of an integral scheme over a field

Let `j` be an open immersion of $\mathrm{Spec}(A)$ into an integral scheme `Z` over a field `k`.
Then `A` is contained in the function field of `Z`, which is its fraction field, and the canonical
forms on the image of `j` are the forms that are regular in height one on `A`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isFractionRing_toFunctionField`: the function field of `Z` is the
  fraction field of `A`.
* `AlgebraicGeometry.Scheme.Hom.genericSection_mem_canonicalForms_iff`: the canonical forms on the
  chart.

## Tags

open immersion, function field, canonical module
-/

public section

universe u

open CategoryTheory TopologicalSpace Opposite
open scoped KaehlerDifferential

namespace AlgebraicGeometry.Scheme.Hom

section

variable {Z : Scheme.{u}} [IsIntegral Z] {A : CommRingCat.{u}} [Nontrivial A] (j : Spec A ⟶ Z)
  [IsOpenImmersion j]

/-- For charts $\mathrm{Spec}(B) → \mathrm{Spec}(A) → Z$ the homomorphisms to the function field are
compatible. -/
theorem toFunctionField_comp {B : CommRingCat.{u}} [Nontrivial B] (i : Spec B ⟶ Z)
    [IsOpenImmersion i] {ρ : A ⟶ B} (h : Spec.map ρ ≫ j = i) (a : A) :
    i.toFunctionField (ρ a) = j.toFunctionField a := by
  obtain ⟨s, rfl, hs⟩ := j.exists_germToFunctionField_eq a
  have hi : ⊤ ≤ i ⁻¹ᵁ j.opensRange := fun x _ ↦ ⟨Spec.map ρ x, by rw [← h]; rfl⟩
  have h1 : j.appSpec _ j.top_le_preimage_opensRange ≫ ρ = i.appSpec _ hi := by
    have h2 : j.appLE j.opensRange ⊤ j.top_le_preimage_opensRange ≫ (Spec.map ρ).appTop =
        i.appLE j.opensRange ⊤ hi := by
      subst h
      rw [appTop, app_eq_appLE]
      exact appLE_comp_appLE ..
    rw [appSpec, Category.assoc, ← ΓSpecIso_naturality, reassoc_of% h2, appSpec]
  rw [← hs, ← i.toFunctionField_appSpec hi]
  exact congrArg _ congr($h1 s)

/-- The function field of `Z` is the fraction field of the ring of a chart. -/
theorem isFractionRing_toFunctionField :
    letI := j.toFunctionField.toAlgebra
    IsFractionRing A Z.functionField := by
  let := j.toFunctionField.toAlgebra
  have hinj : Function.Injective (algebraMap A Z.functionField) := j.toFunctionField_injective
  have : FaithfulSMul A Z.functionField := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have := functionField_isFractionRing_of_isAffineOpen Z _ (isAffineOpen_opensRange j)
  refine .of_field _ _ fun z ↦ ?_
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective Γ(Z, j.opensRange) z
  exact ⟨j.appSpec _ j.top_le_preimage_opensRange x, j.appSpec _ j.top_le_preimage_opensRange y,
    (congrArg₂ _ (j.toFunctionField_appSpec _ x) (j.toFunctionField_appSpec _ y)).symm⟩

end

variable {k : Type u} [Field k] {Z : Scheme.{u}} [IsIntegral Z] (f : Z ⟶ Spec (.of k)) {A : Type u}
  [CommRing A] [Nontrivial A] [Algebra k A] (j : Spec (.of A) ⟶ Z) [IsOpenImmersion j]
  (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k A)))

include hj

/-- The homomorphism from the ring of a chart to the function field is `k`-linear. -/
theorem isScalarTower_toFunctionField :
    letI : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
    letI : Algebra A Z.functionField := j.toFunctionField.toAlgebra
    IsScalarTower k A Z.functionField := by
  let : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
  let : Algebra A Z.functionField := j.toFunctionField.toAlgebra
  let := Scheme.algebraSectionsOfField k f j.opensRange
  have := Scheme.isScalarTower_algebraSectionsOfField k f j.opensRange
  have h : ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ Z.presheaf.map (homOfLE le_top).op) ≫
      j.appSpec _ j.top_le_preimage_opensRange = CommRingCat.ofHom (algebraMap k A) := by
    have h1 : f.appTop ≫ Z.presheaf.map (homOfLE le_top).op ≫
        j.appLE j.opensRange ⊤ j.top_le_preimage_opensRange = (j ≫ f).appTop := by
      rw [comp_appTop]
      exact congrArg (f.appTop ≫ ·) ((map_appLE ..).trans j.app_eq_appLE.symm)
    simp only [appSpec, Category.assoc, reassoc_of% h1]
    rw [hj, ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  refine .of_algebraMap_eq fun c ↦ ?_
  rw [IsScalarTower.algebraMap_apply k Γ(Z, j.opensRange) Z.functionField]
  exact (j.toFunctionField_appSpec _ _).symm.trans (congrArg _ congr($h c))

/-- The canonical forms on the image of a chart are the forms of the function field that are regular
in height one on the ring of the chart. -/
theorem genericSection_mem_canonicalForms_iff (d : ℕ) :
    letI : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
    letI : Algebra A Z.functionField := j.toFunctionField.toAlgebra
    haveI := isScalarTower_toFunctionField (k := k) (A := A) f j hj
    ∀ ω : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      Scheme.genericSection Z _ j.opensRange ω ∈
          (Scheme.canonicalForms k f d).obj (op j.opensRange) ↔
        KaehlerDifferential.IsRegularInHeightOne k A ω := by
  let : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
  let : Algebra A Z.functionField := j.toFunctionField.toAlgebra
  have := isScalarTower_toFunctionField (k := k) (A := A) f j hj
  let := Scheme.algebraSectionsOfField k f j.opensRange
  have := Scheme.isScalarTower_algebraSectionsOfField k f j.opensRange
  intro ω
  rw [(isAffineOpen_opensRange j).genericSection_mem_canonicalForms_iff k f d]
  let e := (asIso (j.appSpec _ j.top_le_preimage_opensRange)).commRingCatIsoToRingEquiv
  have he (s) : algebraMap A Z.functionField (e s) = algebraMap _ Z.functionField s :=
    j.toFunctionField_appSpec _ s
  exact ⟨fun h ↦ h.of_ringEquiv e he, fun h ↦ h.of_ringEquiv e.symm fun a ↦ by
    rw [← he, RingEquiv.apply_symm_apply]⟩

end AlgebraicGeometry.Scheme.Hom
