/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.Defs
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameCovers.AffineNormalization

/-!
# The normalization of an affine scheme in an algebra over its function field

## Main results

* `AlgebraicGeometry.Scheme.exists_iso_normalizationIn_spec`: the normalization of
  $\operatorname{Spec}(B)$ in `L` is the spectrum of the integral closure of `B` in `L`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Setup 9.15.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 035H.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- Let `B` be a domain and `L` an algebra over the function field `K` of $\operatorname{Spec}(B)$.
The normalization of $\operatorname{Spec}(B)$ in `L` is the spectrum of the integral closure of `B`
in `L` ([Lan26m, Setup 9.15]). -/
theorem exists_iso_normalizationIn_spec {B : CommRingCat.{u}} [IsDomain B] {L : Type u}
    [CommRing L] [Algebra B L] (φ : (Spec B).functionField ⟶ .of L)
    (hφ : ∀ b : B, φ (algebraMap B (Spec B).functionField b) = algebraMap B L b) :
    ∃ e : Spec (.of (integralClosure B L)) ≅ normalizationIn φ, e.hom ≫ fromNormalizationIn φ =
      Spec.map (CommRingCat.ofHom (algebraMap B (integralClosure B L))) := by
  let ψ : B ⟶ .of (integralClosure B L) := CommRingCat.ofHom (algebraMap B (integralClosure B L))
  let χ : CommRingCat.of (integralClosure B L) ⟶ .of L :=
    CommRingCat.ofHom (integralClosure B L).val.toRingHom
  have hψ : IsIntegralHom (Spec.map ψ) :=
    (IsIntegralHom.SpecMap_iff).2 (algebraMap_isIntegral_iff.2 inferInstance)
  have h1 : specOfFunctionField φ = Spec.map χ ≫ Spec.map ψ := by
    refine (congrArg (Spec.map φ ≫ ·) (Spec.fromSpecStalk_eq' _ _)).trans ?_
    refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp ψ χ))
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hφ))
  have := TameCovers.isIso_normalizationDesc_of_iso_specMap ψ χ Subtype.val_injective
    (fun b hb ↦ ⟨⟨b, hb⟩, rfl⟩) (Iso.refl _) (Iso.refl _) (Spec.map χ) (Spec.map ψ)
    (specOfFunctionField φ) (by simp) (by simp) h1
  refine ⟨(asIso ((specOfFunctionField φ).normalizationDesc _ _ h1)).symm, ?_⟩
  rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, Hom.normalizationDesc_comp]

end AlgebraicGeometry.Scheme
