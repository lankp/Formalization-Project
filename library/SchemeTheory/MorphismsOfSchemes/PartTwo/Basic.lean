/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PartTwo/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Locality.Hxy
public import SchemeTheory.MorphismsOfSchemes.ConormalOpenFactorizations.Basic
public import SchemeTheory.MorphismsOfSchemes.DiagonalConormal.Retraction
public import SchemeTheory.MorphismsOfSchemes.Generators.Kernel

/-!
# The isomorphism of the conormal sheaf with `I / I²` on elements

Let `i : Z ⟶ X` be an immersion and `V` an affine open of `X` with `i⁻¹V ≅ Spec (Γ(X, V) ⧸ I)`. The
isomorphism of the sections of the conormal sheaf over `V` with `I / I²` takes the section given by
`a ∈ I` to the class of `a`.

## Main results

* `DCAG.ConormalPullback.conormalAffineSectionsIsoCotangent_toCotangent`: this statement.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.ConormalPullback

/-- If `pullback i V.ι ≅ Spec (Γ(X, V) ⧸ I)`, then `i^♯` vanishes on `I`. -/
theorem mem_ker_app_of_mem {Z X : Scheme.{u}} (i : Z ⟶ X)
    (V : X.Opens) (hV : IsAffineOpen V) (I : Ideal Γ(X, V))
    (e : Limits.pullback i V.ι ≅ Spec (.of (Γ(X, V) ⧸ I)))
    (he : Limits.pullback.snd i V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (a : I) : (i.app V).hom (a : Γ(X, V)) = 0 :=
  ((DCAG.DiagonalPresentation.presentation_ideal_eq i V hV I e he).symm.trans
    (DCAG.Conormal.Generators.presentationIdeal_eq_ker_app i V hV)) ▸ a.2

/-- The isomorphism of the ideal sheaf of `f` over `O` with that of `f ∣_ O` commutes with the
inclusions in the structure sheaves, on sections over `W`. -/
theorem image_restrictIdealSheafIso' {A B : Scheme.{u}} (f : A ⟶ B) (O : B.Opens)
    (W : O.toScheme.Opens) (h : O.ι ''ᵁ W ≤ O)
    (y : (DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom).val.obj (.op O)) :
    (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom (f ∣_ O).toLRSHom.toShHom))).val.app (.op W)
        ((DCAG.Conormal.Restriction.restrictIdealSheafIso' f O).hom.val.app (.op W)
          ((DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom).val.map
            (homOfLE h).op y)) =
      (O.ι.appIso W).hom ((B.presheaf.map (homOfLE h).op).hom
        ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom f.toLRSHom.toShHom))).val.app (.op O) y)) := by
  refine Eq.trans (DCAG.Conormal.Locality.restrictIdealSheafIso'_app_ι f O W _) ?_
  refine congrArg (O.ι.appIso W).hom ?_
  refine Eq.trans (PresheafOfModules.naturality_apply
    (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
      (structureSheafHom f.toLRSHom.toShHom))).val (homOfLE h).op y) ?_
  exact DCAG.Conormal.Locality.unitModule_val_map h _

/-- For opens `V ≤ C` of `X`, the two maps from the functions on `V` to the global functions on the
open `C.ι⁻¹V` of `C` agree. -/
theorem appIso_res_appLE_eq_isoOfLE_appTop {X : Scheme.{u}} (C V : X.Opens) (hle : V ≤ C)
    (a : Γ(X, V)) :
    (((C.ι ⁻¹ᵁ V).ι.appIso ⊤).hom
        ((C.toScheme.presheaf.map
            (homOfLE (Scheme.Opens.ι_image_top (C.ι ⁻¹ᵁ V)).le).op).hom
          ((C.ι.appLE V (C.ι ⁻¹ᵁ V) le_rfl).hom a))) =
      ((Scheme.Opens.isoOfLE hle).hom.appTop).hom (V.topIso.inv.hom a) := by
  have hcomp : (Scheme.Opens.isoOfLE hle).hom ≫ V.ι = (C.ι ⁻¹ᵁ V).ι ≫ C.ι :=
    Scheme.Opens.isoOfLE_hom_ι hle
  have hA : (C.ι ⁻¹ᵁ V).ι.appLE (C.ι ⁻¹ᵁ V) ⊤
        (le_of_eq (C.ι ⁻¹ᵁ V).ι_preimage_self.symm) =
      C.toScheme.presheaf.map (homOfLE (Scheme.Opens.ι_image_top (C.ι ⁻¹ᵁ V)).le).op := by
    rw [Scheme.Opens.ι_appLE]
  have hB : V.ι.appLE V ⊤ (le_of_eq V.ι_preimage_self.symm) = V.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    exact congrArg X.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  have hC : (Scheme.Opens.isoOfLE hle).hom.appLE ⊤ ⊤ le_rfl =
      (Scheme.Opens.isoOfLE hle).hom.appTop :=
    Scheme.Hom.appLE_eq_app _
  have hring : C.ι.appLE V (C.ι ⁻¹ᵁ V) le_rfl ≫
        (C.ι ⁻¹ᵁ V).ι.appLE (C.ι ⁻¹ᵁ V) ⊤
          (le_of_eq (C.ι ⁻¹ᵁ V).ι_preimage_self.symm) =
      V.ι.appLE V ⊤ (le_of_eq V.ι_preimage_self.symm) ≫
        (Scheme.Opens.isoOfLE hle).hom.appLE ⊤ ⊤ le_rfl := by
    rw [Scheme.Hom.appLE_comp_appLE (C.ι ⁻¹ᵁ V).ι C.ι V (C.ι ⁻¹ᵁ V) ⊤ le_rfl
        (le_of_eq (C.ι ⁻¹ᵁ V).ι_preimage_self.symm),
      Scheme.Hom.appLE_comp_appLE (Scheme.Opens.isoOfLE hle).hom V.ι V ⊤ ⊤
        (le_of_eq V.ι_preimage_self.symm) le_rfl]
    exact (DCAG.DiagonalConormal.appLE_congr hcomp V ⊤ _ _).symm
  have h1 := congr($(hring) a)
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h1
  rw [Scheme.Opens.ι_appIso]
  exact (congr($(hA) ((C.ι.appLE V (C.ι ⁻¹ᵁ V) le_rfl).hom a))).symm.trans
    (h1.trans ((congr($(hC)
        ((V.ι.appLE V ⊤ (le_of_eq V.ι_preimage_self.symm)).hom a))).trans
      (congrArg (fun z ↦ ((Scheme.Opens.isoOfLE hle).hom.appTop).hom z)
        (congr($(hB) a)))))

/-- The preimage of `V` under `i` is that of `i.coborderRange.ι⁻¹V` under `i.liftCoborder`. -/
theorem preimage_eq_liftCoborder_preimage {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
    (V : X.Opens) : i ⁻¹ᵁ V = i.liftCoborder ⁻¹ᵁ (i.coborderRange.ι ⁻¹ᵁ V) := by
  rw [← Scheme.Hom.comp_preimage, i.liftCoborder_ι]

/-- Every `a ∈ I` is the image of a section of the ideal sheaf of `i` over `V`. -/
theorem exists_idealSection {Z X : Scheme.{u}} (i : Z ⟶ X)
    (V : X.Opens) (hV : IsAffineOpen V) (I : Ideal Γ(X, V))
    (e : Limits.pullback i V.ι ≅ Spec (.of (Γ(X, V) ⧸ I)))
    (he : Limits.pullback.snd i V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (a : I) :
    ∃ x₀ : (DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom).val.obj (.op V),
      ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom i.toLRSHom.toShHom))).val.app (.op V)).hom x₀ = (a : Γ(X, V)) :=
  (DCAG.Conormal.AffineCotangent.Sections.exists_idealSheaf_section_iff i V _).mpr
    (mem_ker_app_of_mem i V hV I e he a)

/-- If sections `y₀` of the ideal sheaf of `i.liftCoborder` and `x₀` of the ideal sheaf of `i` over
`V` both have image `a`, then their restrictions to the scheme `V` have the same image. -/
theorem image_restrictIdealSheafIso_eq_isoOfLE {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
    (V : X.Opens) (hV : IsAffineOpen V) (I : Ideal Γ(X, V))
    (e : Limits.pullback i V.ι ≅ Spec (.of (Γ(X, V) ⧸ I)))
    (he : Limits.pullback.snd i V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (a : I)
    (y₀ : (DCAG.ClosedImmersion.idealSheaf i.liftCoborder.toLRSHom.toShHom).val.obj
      (.op (i.coborderRange.ι ⁻¹ᵁ V)))
    (x₀ : (DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom).val.obj (.op V))
    (hy₀ : (i.coborderRange.ι.appLE V (i.coborderRange.ι ⁻¹ᵁ V) le_rfl).hom (a : Γ(X, V)) =
      (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom i.liftCoborder.toLRSHom.toShHom))).val.app
          (.op (i.coborderRange.ι ⁻¹ᵁ V)) y₀)
    (hx₀ : ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom i.toLRSHom.toShHom))).val.app (.op V)).hom x₀ = (a : Γ(X, V))) :
    ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom
            (i.liftCoborder ∣_ (i.coborderRange.ι ⁻¹ᵁ V)).toLRSHom.toShHom))).val.app
            (.op ⊤)).hom
          (((DCAG.Conormal.Restriction.restrictIdealSheafIso' i.liftCoborder
              (i.coborderRange.ι ⁻¹ᵁ V)).hom.val.app (.op ⊤)).hom
            (((DCAG.ClosedImmersion.idealSheaf
              i.liftCoborder.toLRSHom.toShHom).val.map
              (homOfLE (Scheme.Opens.ι_image_top
                (i.coborderRange.ι ⁻¹ᵁ V)).le).op).hom y₀)) =
        ((SheafOfModules.unitToPushforwardObjUnit (structureSheafHom
            (Scheme.Opens.isoOfLE
              (DCAG.Conormal.AffineCotangent.le_coborderRange_of_isoSpecQuotient
                i V hV I e he)).hom.toLRSHom.toShHom)).val.app
            (.op ⊤)).hom
          (((kernel.ι (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom
            (i ∣_ V).toLRSHom.toShHom))).val.app (.op ⊤)).hom
            (DCAG.Conormal.Generators.restrictIdealSectionTop i V x₀)) := by
  have hle := DCAG.Conormal.AffineCotangent.le_coborderRange_of_isoSpecQuotient i V hV I e he
  refine Eq.trans (image_restrictIdealSheafIso' i.liftCoborder (i.coborderRange.ι ⁻¹ᵁ V) ⊤
    (Scheme.Opens.ι_image_top (i.coborderRange.ι ⁻¹ᵁ V)).le y₀) ?_
  rw [← hy₀]
  refine Eq.trans (appIso_res_appLE_eq_isoOfLE_appTop i.coborderRange V hle (a : Γ(X, V))) ?_
  refine congrArg (fun z ↦ ((Scheme.Opens.isoOfLE hle).hom.appTop).hom z) ?_
  refine Eq.trans ?_ (DCAG.Conormal.Generators.image_restrictIdealSectionTop
    i V x₀).symm
  exact congrArg V.topIso.inv.hom hx₀.symm

/-- Let `i : Z ⟶ X` be an immersion, `V` an affine open of `X` with `i⁻¹V ≅ Spec (Γ(X, V) ⧸ I)`, and
`a ∈ I`. If a section `y₀` of the ideal sheaf of `i.liftCoborder` over `V` has image `a`, then the
isomorphism with `I / I²` takes the section of the conormal sheaf given by `y₀` to the class of `a`.
-/
theorem conormalAffineSectionsIsoCotangent_toCotangent {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsImmersion i] (V : X.Opens) (hV : IsAffineOpen V) (I : Ideal Γ(X, V))
    (e : Limits.pullback i V.ι ≅ Spec (.of (Γ(X, V) ⧸ I)))
    (he : Limits.pullback.snd i V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (a : I)
    (y₀ : (DCAG.ClosedImmersion.idealSheaf i.liftCoborder.toLRSHom.toShHom).val.obj
      (.op (i.coborderRange.ι ⁻¹ᵁ V)))
    (hy₀ : (i.coborderRange.ι.appLE V (i.coborderRange.ι ⁻¹ᵁ V) le_rfl).hom (a : Γ(X, V)) =
      (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom i.liftCoborder.toLRSHom.toShHom))).val.app
          (.op (i.coborderRange.ι ⁻¹ᵁ V)) y₀) :
    (DCAG.Conormal.CotangentAppIso.conormalAffineSectionsIsoCotangent i V hV I e he).hom.hom
        (((DCAG.Conormal.conormalSheaf i).val.map
            (eqToHom (preimage_eq_liftCoborder_preimage i V)).op).hom
          (((DCAG.Conormal.conormalQuotientMap i i.coborderRange i.liftCoborder
            i.liftCoborder_ι).val.app (.op (i.coborderRange.ι ⁻¹ᵁ V))).hom y₀)) =
      I.toCotangent a := by
  obtain ⟨x₀, hx₀⟩ := exists_idealSection i V hV I e he a
  exact DCAG.ConormalLocality.conormalAffineSectionsIsoCotangent_apply_of_image i V hV I e he
    (preimage_eq_liftCoborder_preimage i V) a y₀ x₀ hx₀
    (image_restrictIdealSheafIso_eq_isoOfLE i V hV I e he a y₀ x₀ hy₀ hx₀)

end DCAG.ConormalPullback
