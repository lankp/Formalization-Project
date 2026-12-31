/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DiagonalQuotientPresentation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.AffineIdentification
public import SchemeTheory.MorphismsOfSchemes.CotangentAppIso.Sections
public import SchemeTheory.MorphismsOfSchemes.DiagonalChartPresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.LeibnizDerivation.Chart
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The ideal of the diagonal over an affine open

Let `f : X ⟶ S` be a morphism of schemes and `U` an affine open of `X` over an affine open of `S`.
Over the open `W = p₁⁻¹U ⊓ p₂⁻¹U` of `X ×_S X` the diagonal is the spectrum of `Γ(X ×_S X, W) ⧸ I`,
where `I` is the kernel of `Γ(X ×_S X, W) ⟶ Γ(X, U)`.

## Main results

* `DCAG.DiagonalPresentation.presentation_ideal_eq`: if `pullback i V.ι ≅ Spec (Γ(X, V) ⧸ I)`, then
  `I` is the kernel of the map on global sections.
* `DCAG.DiagonalPresentation.isClosedImmersion_diagonal_morphismRestrict`: the diagonal is a closed
  immersion over `W`.
* `DCAG.DiagonalPresentation.exists_diagonalPresentation_ker`: the isomorphism with the spectrum.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
* [Stacks Project, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

noncomputable section

namespace DCAG.DiagonalPresentation

/-- An isomorphism of schemes is an isomorphism on global sections. -/
theorem isIso_appTop_of_iso {A B : Scheme.{u}} (ε : A ≅ B) : IsIso ε.hom.appTop := by
  refine ⟨ε.inv.appTop, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_appTop, ε.inv_hom_id, Scheme.Hom.id_appTop]
  · rw [← Scheme.Hom.comp_appTop, ε.hom_inv_id, Scheme.Hom.id_appTop]

/-- The kernel of a ring map does not change under composition with an isomorphism. -/
private theorem ker_hom_comp_of_isIso {A B C : CommRingCat.{u}} (g : A ⟶ B) (h : B ⟶ C)
    [IsIso h] : RingHom.ker (g ≫ h).hom = RingHom.ker g.hom :=
  RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso h).1

section General

variable {Z X : Scheme.{u}} (i : Z ⟶ X) (V : X.Opens) (hV : IsAffineOpen V)

/-- If `pullback i V.ι ≅ Spec (Γ(X, V) ⧸ I)` over `V ≅ Spec Γ(X, V)`, then `I` is the kernel of the
map on global sections. -/
theorem presentation_ideal_eq (I : Ideal Γ(X, V))
    (e : Limits.pullback i V.ι ≅ Spec (.of (Γ(X, V) ⧸ I)))
    (he : Limits.pullback.snd i V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    RingHom.ker ((Scheme.ΓSpecIso Γ(X, V)).inv ≫
      (Limits.pullback.snd i V.ι ≫ hV.isoSpec.hom).appTop).hom = I := by
  have := isIso_appTop_of_iso e
  rw [he, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, ker_hom_comp_of_isIso]
  exact Ideal.mk_ker

end General

section Diagonal

variable {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens) {V : S.Opens}

/-- If `U` is affine and lies over an affine open `V` of `S`, then the diagonal is a closed
immersion over `p₁⁻¹U ⊓ p₂⁻¹U`. -/
@[ega "IV 16.3.1" "partial"]
theorem isClosedImmersion_diagonal_morphismRestrict (hV : IsAffineOpen V) (hU : IsAffineOpen U)
    (hUV : U ≤ f ⁻¹ᵁ V) :
    IsClosedImmersion (pullback.diagonal f ∣_ DCAG.LeibnizDerivation.ambientChart f U) := by
  have h0 : IsClosedImmersion ((pullback.diagonal f).resLE
      (DCAG.LeibnizDerivation.ambientChart f U) U
      (DCAG.LeibnizDerivation.le_diagonal_preimage_ambientChart f U)) :=
    DCAG.LeibnizDerivation.isClosedImmersion_diagRes f U hV hU hUV
  have h1 := (Scheme.Hom.resLE_congr (pullback.diagonal f)
      (DCAG.LeibnizDerivation.le_diagonal_preimage_ambientChart f U) rfl
      (DCAG.LeibnizDerivation.diagonal_preimage_ambientChart f U).symm
      @IsClosedImmersion).1 h0
  rw [← Scheme.Hom.resLE_eq_morphismRestrict (pullback.diagonal f)
    (U := DCAG.LeibnizDerivation.ambientChart f U)]
  exact h1

/-- If `U` is affine and lies over an affine open `V` of `S`, then the diagonal over `W = p₁⁻¹U ⊓
p₂⁻¹U` is `Spec (Γ(X ×_S X, W) ⧸ I)` for an ideal `I`. -/
theorem exists_diagonalPresentation (hV : IsAffineOpen V) (hU : IsAffineOpen U)
    (hUV : U ≤ f ⁻¹ᵁ V) :
    ∃ (I : Ideal Γ(Limits.pullback f f, DCAG.LeibnizDerivation.ambientChart f U))
      (e : Limits.pullback (pullback.diagonal f)
          (DCAG.LeibnizDerivation.ambientChart f U).ι ≅
        Spec (.of (Γ(Limits.pullback f f, DCAG.LeibnizDerivation.ambientChart f U) ⧸ I))),
      Limits.pullback.snd (pullback.diagonal f)
            (DCAG.LeibnizDerivation.ambientChart f U).ι ≫
          (DCAG.LeibnizDerivation.isAffineOpen_ambientChart f U hV hU hUV).isoSpec.hom =
        e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) :=
  DCAG.Conormal.exists_affineModel_of_isClosedImmersion_restrict (pullback.diagonal f)
    (DCAG.LeibnizDerivation.ambientChart f U)
    (DCAG.LeibnizDerivation.isAffineOpen_ambientChart f U hV hU hUV)
    (isClosedImmersion_diagonal_morphismRestrict f U hV hU hUV)

/-- The map on global sections of `pullback Δ W.ι ⟶ W ≅ Spec Γ(X ×_S X, W)`, for `W = p₁⁻¹U ⊓
p₂⁻¹U`, is that of the restricted diagonal followed by an isomorphism. -/
theorem ΓSpecIso_inv_comp_appTop_eq (hV : IsAffineOpen V) (hU : IsAffineOpen U)
    (hUV : U ≤ f ⁻¹ᵁ V) :
    (Scheme.ΓSpecIso Γ(Limits.pullback f f,
          DCAG.LeibnizDerivation.ambientChart f U)).inv ≫
        (Limits.pullback.snd (pullback.diagonal f)
            (DCAG.LeibnizDerivation.ambientChart f U).ι ≫
          (DCAG.LeibnizDerivation.isAffineOpen_ambientChart f U hV hU hUV).isoSpec.hom).appTop =
      (DCAG.LeibnizDerivation.ambientChart f U).topIso.inv ≫
        (pullback.diagonal f ∣_ DCAG.LeibnizDerivation.ambientChart f U).appTop ≫
          (pullbackRestrictIsoRestrict (pullback.diagonal f)
            (DCAG.LeibnizDerivation.ambientChart f U)).hom.appTop := by
  rw [Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_hom_appTop, Category.assoc,
    Iso.inv_hom_id_assoc, ← pullbackRestrictIsoRestrict_hom_morphismRestrict
      (pullback.diagonal f) (DCAG.LeibnizDerivation.ambientChart f U),
    Scheme.Hom.comp_appTop]

/-- The map on global sections of the diagonal over `p₁⁻¹U ⊓ p₂⁻¹U` is `diagAppLE f U` up to
isomorphisms. -/
theorem topIso_inv_comp_morphismRestrict_appTop_eq :
    (DCAG.LeibnizDerivation.ambientChart f U).topIso.inv ≫
        (pullback.diagonal f ∣_ DCAG.LeibnizDerivation.ambientChart f U).appTop =
      DCAG.DiagonalChart.diagAppLE f U ≫
        X.presheaf.map
            (eqToHom (DCAG.LeibnizDerivation.diagonal_preimage_ambientChart f U)).op ≫
          (pullback.diagonal f ⁻¹ᵁ
            DCAG.LeibnizDerivation.ambientChart f U).topIso.inv := by
  rw [← Scheme.Hom.resLE_eq_morphismRestrict (pullback.diagonal f)
      (U := DCAG.LeibnizDerivation.ambientChart f U), Scheme.Hom.appTop,
    Scheme.Hom.resLE_app_top, ← Category.assoc, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp, ← Category.assoc]
  congr 1
  exact (Scheme.Hom.appLE_map' (pullback.diagonal f) le_rfl
    (DCAG.LeibnizDerivation.diagonal_preimage_ambientChart f U)).symm

/-- The kernel of the map on global sections of `pullback Δ W.ι ⟶ W ≅ Spec Γ(X ×_S X, W)`, for `W =
p₁⁻¹U ⊓ p₂⁻¹U`, is the kernel of `diagAppLE f U`. -/
theorem presentationIdeal_eq_ker_diagAppLE (hV : IsAffineOpen V) (hU : IsAffineOpen U)
    (hUV : U ≤ f ⁻¹ᵁ V) :
    RingHom.ker ((Scheme.ΓSpecIso Γ(Limits.pullback f f,
          DCAG.LeibnizDerivation.ambientChart f U)).inv ≫
        (Limits.pullback.snd (pullback.diagonal f)
            (DCAG.LeibnizDerivation.ambientChart f U).ι ≫
          (DCAG.LeibnizDerivation.isAffineOpen_ambientChart f U hV hU
            hUV).isoSpec.hom).appTop).hom =
      RingHom.ker (DCAG.DiagonalChart.diagAppLE f U).hom := by
  have hmap : IsIso (X.presheaf.map
      (eqToHom (DCAG.LeibnizDerivation.diagonal_preimage_ambientChart f U)).op) := by
    rw [eqToHom_op, eqToHom_map]; infer_instance
  have hpb := isIso_appTop_of_iso
    (pullbackRestrictIsoRestrict (pullback.diagonal f)
      (DCAG.LeibnizDerivation.ambientChart f U))
  have key : (Scheme.ΓSpecIso Γ(Limits.pullback f f,
        DCAG.LeibnizDerivation.ambientChart f U)).inv ≫
      (Limits.pullback.snd (pullback.diagonal f)
          (DCAG.LeibnizDerivation.ambientChart f U).ι ≫
        (DCAG.LeibnizDerivation.isAffineOpen_ambientChart f U hV hU
          hUV).isoSpec.hom).appTop =
      DCAG.DiagonalChart.diagAppLE f U ≫
        (X.presheaf.map
            (eqToHom (DCAG.LeibnizDerivation.diagonal_preimage_ambientChart f U)).op ≫
          (pullback.diagonal f ⁻¹ᵁ
              DCAG.LeibnizDerivation.ambientChart f U).topIso.inv ≫
            (pullbackRestrictIsoRestrict (pullback.diagonal f)
              (DCAG.LeibnizDerivation.ambientChart f U)).hom.appTop) := by
    rw [ΓSpecIso_inv_comp_appTop_eq f U hV hU hUV, ← Category.assoc,
      topIso_inv_comp_morphismRestrict_appTop_eq f U]
    simp only [Category.assoc]
  rw [key, ker_hom_comp_of_isIso]

/-- If `U` is affine and lies over an affine open `V` of `S`, then the diagonal over `W = p₁⁻¹U ⊓
p₂⁻¹U` is `Spec (Γ(X ×_S X, W) ⧸ I)`, where `I` is the kernel of `diagAppLE f U`. -/
theorem exists_diagonalPresentation_ker (hV : IsAffineOpen V) (hU : IsAffineOpen U)
    (hUV : U ≤ f ⁻¹ᵁ V) :
    ∃ e : Limits.pullback (pullback.diagonal f)
        (DCAG.LeibnizDerivation.ambientChart f U).ι ≅
      Spec (.of (Γ(Limits.pullback f f, DCAG.LeibnizDerivation.ambientChart f U) ⧸
        RingHom.ker (DCAG.DiagonalChart.diagAppLE f U).hom)),
      Limits.pullback.snd (pullback.diagonal f)
            (DCAG.LeibnizDerivation.ambientChart f U).ι ≫
          (DCAG.LeibnizDerivation.isAffineOpen_ambientChart f U hV hU hUV).isoSpec.hom =
        e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (RingHom.ker (DCAG.DiagonalChart.diagAppLE f U).hom))) := by
  obtain ⟨I, e, he⟩ := exists_diagonalPresentation f U hV hU hUV
  have hI : I = RingHom.ker (DCAG.DiagonalChart.diagAppLE f U).hom :=
    (presentation_ideal_eq (pullback.diagonal f) _
        (DCAG.LeibnizDerivation.isAffineOpen_ambientChart f U hV hU hUV) I e he).symm.trans
      (presentationIdeal_eq_ker_diagAppLE f U hV hU hUV)
  subst hI
  exact ⟨e, he⟩

end Diagonal

end DCAG.DiagonalPresentation

end
