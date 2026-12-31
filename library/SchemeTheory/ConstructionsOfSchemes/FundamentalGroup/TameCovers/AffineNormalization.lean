/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FundamentalGroup/TameCovers/AffineNormalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Normalization.RelativeSmoothBaseChange

/-!
# Relative normalization of a morphism of affine schemes

Let `ψ : A ⟶ C` be an integral ring map and `χ : C ⟶ B` an injective one whose image is the integral
closure of `A` in `B`. Then the relative normalization of `Spec B ⟶ Spec A` is `Spec C`.

## Main results

* `AlgebraicGeometry.TameCovers.isIso_normalizationDesc_specMap`: the canonical morphism to `Spec C`
  is an isomorphism.
* `AlgebraicGeometry.TameCovers.isIso_normalizationDesc_of_iso_specMap`: the same for schemes
  isomorphic to these.

## References

* [Stacks Project, Tag 035H](https://stacks.math.columbia.edu/tag/035H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.TameCovers

/-- A morphism of affine schemes that is an isomorphism on global sections is an isomorphism. -/
private lemma isIso_of_isIso_appTop {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    [IsIso f.appTop] : IsIso f := by
  have : f = X.isoSpec.hom ≫ (Spec.map f.appTop ≫ Y.isoSpec.inv) := by
    rw [Scheme.isoSpec_inv_naturality f, Iso.hom_inv_id_assoc]
  rw [this]
  infer_instance

/-- If a morphism is an isomorphism from the global sections to the sections over `U = ⊤`, it is an
isomorphism on global sections. -/
private lemma isIso_appTop_of_isIso_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens}
    (hU : U = ⊤) (h : U ≤ f ⁻¹ᵁ ⊤) [IsIso (f.appLE ⊤ U h)] : IsIso f.appTop := by
  subst hU
  rwa [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]

/-- Let `p : Spec B ⟶ Spec A` be the morphism of `ψ ≫ χ`. On global sections, the morphism from its
relative normalization to `Spec C` followed by the inclusion into the sections of `Spec B` is
`χ`. -/
private lemma normalizationDesc_appLE_apply {A C B : CommRingCat.{u}} (ψ : A ⟶ C) (χ : C ⟶ B)
    [IsIntegralHom (Spec.map ψ)] (c : Γ(Spec C, ⊤)) :
    letI : Algebra Γ(Spec A, ⊤) Γ(Spec B, Spec.map (ψ ≫ χ) ⁻¹ᵁ ⊤) :=
      ((Spec.map (ψ ≫ χ)).app ⊤).hom.toAlgebra
    (((Spec.map (ψ ≫ χ)).normalizationObjIso (isAffineOpen_top (Spec A))).hom
      (((Spec.map (ψ ≫ χ)).normalizationDesc (Spec.map χ) (Spec.map ψ) (Spec.map_comp ψ χ)).appLE
        ⊤ ((Spec.map (ψ ≫ χ)).fromNormalization ⁻¹ᵁ ⊤) (by simp) c)).val =
      (Scheme.ΓSpecIso B).inv (χ ((Scheme.ΓSpecIso C).hom c)) := by
  let _ : Algebra Γ(Spec A, ⊤) Γ(Spec B, Spec.map (ψ ≫ χ) ⁻¹ᵁ ⊤) :=
    ((Spec.map (ψ ≫ χ)).app ⊤).hom.toAlgebra
  have hval := ((Spec.map (ψ ≫ χ)).normalizationDesc (Spec.map χ) (Spec.map ψ)
    (Spec.map_comp ψ χ)).appLE ⊤ ((Spec.map (ψ ≫ χ)).fromNormalization ⁻¹ᵁ ⊤) (by simp) ≫=
      (Spec.map (ψ ≫ χ)).normalizationObjIso_hom_val (isAffineOpen_top (Spec A))
  replace hval := hval.trans (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _)
  simp only [Scheme.Hom.toNormalization_normalizationDesc] at hval
  have hχ : (Spec.map χ).appLE ⊤ (Spec.map (ψ ≫ χ) ⁻¹ᵁ ⊤) (by simp) =
      (Scheme.ΓSpecIso C).hom ≫ χ ≫ (Scheme.ΓSpecIso B).inv := by
    rw [Scheme.ΓSpecIso_inv_naturality, Iso.hom_inv_id_assoc]
    exact Scheme.Hom.appLE_eq_app _
  exact congrArg (fun g ↦ g.hom c) (hval.trans hχ)

/-- If `ψ : A ⟶ C` is integral and `χ : C ⟶ B` is injective, and every element of `B` that is
integral over `A` lies in the image of `χ`, the canonical morphism from the relative normalization
of `Spec B ⟶ Spec A` to `Spec C` is an isomorphism. -/
theorem isIso_normalizationDesc_specMap {A C B : CommRingCat.{u}} (ψ : A ⟶ C) (χ : C ⟶ B)
    [IsIntegralHom (Spec.map ψ)] (hχ : Function.Injective χ)
    (hcl : ∀ b : B, (ψ ≫ χ).hom.IsIntegralElem b → ∃ c, χ c = b) :
    IsIso ((Spec.map (ψ ≫ χ)).normalizationDesc (Spec.map χ) (Spec.map ψ)
      (Spec.map_comp ψ χ)) := by
  let p := Spec.map (ψ ≫ χ)
  let _ : Algebra Γ(Spec A, ⊤) Γ(Spec B, p ⁻¹ᵁ ⊤) := (p.app ⊤).hom.toAlgebra
  have : IsAffine p.normalization := isAffine_of_isAffineHom p.fromNormalization
  let ρ := (p.normalizationDesc (Spec.map χ) (Spec.map ψ) (Spec.map_comp ψ χ)).appLE ⊤
    (p.fromNormalization ⁻¹ᵁ ⊤) (by simp)
  let O := p.normalizationObjIso (isAffineOpen_top (Spec A))
  have hρ (c) : (O.hom (ρ c)).val = _ := normalizationDesc_appLE_apply ψ χ c
  suffices h : Function.Bijective (ρ ≫ O.hom) by
    have := (ConcreteCategory.isIso_iff_bijective (ρ ≫ O.hom)).mpr h
    have : IsIso ρ := IsIso.of_isIso_comp_right ρ O.hom
    have := isIso_appTop_of_isIso_appLE
      (p.normalizationDesc (Spec.map χ) (Spec.map ψ) (Spec.map_comp ψ χ))
      (Scheme.Hom.preimage_top p.fromNormalization) _
    exact isIso_of_isIso_appTop _
  refine ⟨fun c c' hcc ↦ ?_, fun z ↦ ?_⟩
  · have h1 : (O.hom (ρ c)).val = (O.hom (ρ c')).val := congrArg Subtype.val hcc
    rw [hρ, hρ] at h1
    exact (Scheme.ΓSpecIso C).commRingCatIsoToRingEquiv.injective
      (hχ ((Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv.symm.injective h1))
  · let _ : Algebra A B := (ψ ≫ χ).hom.toAlgebra
    let _ : Algebra Γ(Spec A, ⊤) Γ(Spec B, ⊤) := p.appTop.hom.toAlgebra
    have hint : _root_.IsIntegral A ((Scheme.ΓSpecIso B).hom z.val) :=
      .map_of_comp_eq (Scheme.ΓSpecIso A).hom.hom (Scheme.ΓSpecIso B).hom.hom
        (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality (ψ ≫ χ))).symm z.2
    obtain ⟨c, hc⟩ := hcl _ hint
    refine ⟨(Scheme.ΓSpecIso C).inv c, Subtype.ext ((hρ _).trans ?_)⟩
    rw [Iso.inv_hom_id_apply, hc]
    exact (Scheme.ΓSpecIso B).hom_inv_id_apply _

/-- Let `p = h ≫ q : W ⟶ T ⟶ Spec A` with `q` integral. If, along isomorphisms `W ≅ Spec B` and
`T ≅ Spec C`, the morphisms `h` and `q` are those of ring maps `χ` and `ψ` as in
`isIso_normalizationDesc_specMap`, the canonical morphism from the relative normalization of `p` to
`T` is an isomorphism. -/
theorem isIso_normalizationDesc_of_iso_specMap {W T : Scheme.{u}} {A C B : CommRingCat.{u}}
    (ψ : A ⟶ C) (χ : C ⟶ B) [IsIntegralHom (Spec.map ψ)] (hχ : Function.Injective χ)
    (hcl : ∀ b : B, (ψ ≫ χ).hom.IsIntegralElem b → ∃ c, χ c = b)
    (u : W ≅ Spec B) (v : T ≅ Spec C) (h : W ⟶ T) (q : T ⟶ Spec A) [IsIntegralHom q]
    (p : W ⟶ Spec A) [QuasiCompact p] [QuasiSeparated p]
    (hh : h ≫ v.hom = u.hom ≫ Spec.map χ) (hq : v.hom ≫ Spec.map ψ = q) (H : p = h ≫ q) :
    IsIso (p.normalizationDesc h q H) := by
  let P := Spec.map (ψ ≫ χ)
  let n₀ := P.normalizationDesc (Spec.map χ) (Spec.map ψ) (Spec.map_comp ψ χ)
  have hn₀ : IsIso n₀ := isIso_normalizationDesc_specMap ψ χ hχ hcl
  have hh' : h = u.hom ≫ Spec.map χ ≫ v.inv := by
    rw [← Category.assoc, ← hh, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hp : u.hom ≫ P = p ≫ 𝟙 _ := by
    rw [Category.comp_id, H, ← hq, hh']
    simp only [P, Spec.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  let m := Scheme.Hom.normalizationMap P p u.hom (𝟙 _) hp
  have hm : IsIso m := Scheme.Hom.isIso_normalizationMap P p u.hom (𝟙 _) hp
  have heq : p.normalizationDesc h q H = m ≫ n₀ ≫ v.inv := by
    apply Scheme.Hom.normalization.hom_ext (f := p) _ _ q
    · rw [Scheme.Hom.toNormalization_normalizationDesc, ← Category.assoc,
        Scheme.Hom.toNormalization_normalizationMap, Category.assoc, ← Category.assoc _ n₀,
        Scheme.Hom.toNormalization_normalizationDesc, hh']
    · exact Scheme.Hom.normalizationDesc_comp _ _ _ _
    · rw [Category.assoc, Category.assoc, ← hq, Iso.inv_hom_id_assoc,
        Scheme.Hom.normalizationDesc_comp, Scheme.Hom.normalizationMap_fromNormalization,
        Category.comp_id]
  rw [heq]
  infer_instance

end AlgebraicGeometry.TameCovers
