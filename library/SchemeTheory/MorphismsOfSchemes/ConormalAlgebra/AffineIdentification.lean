/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalAlgebra/AffineIdentification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGraded
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.RingTheory.Ideal.Cotangent
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.ConormalAlgebra.Pieces
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.ConormalAffineShape.Shape
public import SchemeTheory.Schemes.PullbackSections.Affine

/-!
# The ideal sheaf of an immersion over an affine open

Let `i : Z ⟶ X` be a morphism of schemes and `U` an affine open of `X` with `pullback i U.ι ≅ Spec
(Γ(X, U) ⧸ I)` over `U ≅ Spec Γ(X, U)`. Then `Γ(X, U) ⟶ Γ(Z, i⁻¹U)` is surjective with kernel `I`.
For a closed immersion `i` the pullback of the ideal sheaf has sections `I / I²`.

## Main definitions

* `DCAG.Conormal.idealSheafSectionsIso`: the sections of the ideal sheaf over an open are the kernel
  of the map on functions.
* `DCAG.Conormal.affineIdealPullbackIsoCotangent`: the sections of the pullback of the ideal sheaf
  over an affine open are `I / I²`.

## Main results

* `DCAG.Conormal.isQuasicoherent_idealSheaf`: the ideal sheaf of a closed immersion is
  quasi-coherent.
* `DCAG.Conormal.exists_iso_appLE_quotientMk`: `Γ(X, U) ⟶ Γ(Z, i⁻¹U)` is `Γ(X, U) ⟶ Γ(X, U) ⧸ I`
  followed by an isomorphism.
* `DCAG.Conormal.exists_affineModel_of_isClosedImmersion_restrict`: if `i ∣_ U` is a closed
  immersion, then such an ideal `I` exists.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction Opposite
open scoped Set.Notation TensorProduct ChangeOfRings

universe u

namespace DCAG.Conormal

/-! ### Kernels and surjectivity across a commuting square of rings -/

section CommSq

variable {A B A' B' : CommRingCat.{u}}

/-- If `φ ≫ β = α ≫ ψ` with `α` and `β` isomorphisms, then the kernel of `φ` is the preimage under
`α` of the kernel of `ψ`. -/
theorem ker_eq_comap_of_commSq (φ : A ⟶ B) (ψ : A' ⟶ B')
    (α : A ≅ A') (β : B ≅ B') (h : φ ≫ β.hom = α.hom ≫ ψ) :
    RingHom.ker φ.hom = (RingHom.ker ψ.hom).comap α.hom.hom := by
  have hβ : Function.Injective β.hom.hom := β.commRingCatIsoToRingEquiv.injective
  ext x
  have hx := congrArg (fun f : A ⟶ B' ↦ f.hom x) h
  simp only [CommRingCat.comp_apply] at hx
  simp only [RingHom.mem_ker, Ideal.mem_comap, RingHom.mem_ker]
  refine ⟨fun hk ↦ by rw [← hx, hk, map_zero], fun hk ↦ hβ ?_⟩
  rw [hx, hk, map_zero]

/-- If `φ ≫ β = α ≫ ψ` with `α` and `β` isomorphisms and `ψ` is surjective, then `φ` is surjective.
-/
theorem surjective_of_commSq (φ : A ⟶ B) (ψ : A' ⟶ B')
    (α : A ≅ A') (β : B ≅ B') (h : φ ≫ β.hom = α.hom ≫ ψ)
    (hψ : Function.Surjective ψ.hom) : Function.Surjective φ.hom := by
  have hβ : Function.Injective β.hom.hom := β.commRingCatIsoToRingEquiv.injective
  intro b
  obtain ⟨a, ha⟩ := hψ (β.hom.hom b)
  refine ⟨α.inv.hom a, hβ ?_⟩
  have hx := congrArg (fun f : A ⟶ B' ↦ f.hom (α.inv.hom a)) h
  simp only [CommRingCat.comp_apply] at hx
  rw [← CommRingCat.comp_apply α.inv α.hom, α.inv_hom_id] at hx
  rw [hx]
  simpa using ha

end CommSq

/-! ### Affine opens with affine preimage `Spec (Γ(X, U) ⧸ I)` -/

section AffineModel

variable {Z X : Scheme.{u}} (i : Z ⟶ X) (U : X.Opens) (hU : IsAffineOpen U)
  (I : Ideal Γ(X, U)) (e : pullback i U.ι ≅ Spec (.of (Γ(X, U) ⧸ I)))
  (he : pullback.snd i U.ι ≫ hU.isoSpec.hom =
    e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))

include he

omit he in
/-- If `pullback i U.ι ≅ Spec (Γ(X, U) ⧸ I)`, then `i ⁻¹ᵁ U` is affine. -/
theorem isAffineOpen_preimage_of_affineModel
    (e' : pullback i U.ι ≅ Spec (.of (Γ(X, U) ⧸ I))) : IsAffineOpen (i ⁻¹ᵁ U) :=
  .of_isIso ((pullbackRestrictIsoRestrict i U).symm ≪≫ e').hom

/-- The map `Γ(X, U) ⟶ Γ(Z, i⁻¹U)` is the quotient map by `I` followed by an isomorphism. -/
theorem exists_iso_appLE_quotientMk :
    ∃ γ : CommRingCat.of (Γ(X, U) ⧸ I) ≅ Γ(Z, i ⁻¹ᵁ U),
      i.appLE U (i ⁻¹ᵁ U) le_rfl = CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ γ.hom := by
  set q : Γ(X, U) ⟶ CommRingCat.of (Γ(X, U) ⧸ I) :=
    CommRingCat.ofHom (Ideal.Quotient.mk I) with hq
  set ρ : (i ⁻¹ᵁ U).toScheme ≅ Spec (.of (Γ(X, U) ⧸ I)) :=
    (pullbackRestrictIsoRestrict i U).symm ≪≫ e with hρdef
  have hρ : (i ∣_ U) ≫ hU.isoSpec.hom = ρ.hom ≫ Spec.map q :=
    AffineShape.morphismRestrict_isoSpec_eq i U hU I e he
  set σ : Γ(Spec Γ(X, U), ⊤) ≅ Γ((U : Scheme), ⊤) :=
    Scheme.ΓSpecIso Γ(X, U) ≪≫ U.topIso.symm with hσ
  have h2 : σ.hom ≫ (i ∣_ U).appTop = (Spec.map q).appTop ≫ ρ.hom.appTop := by
    rw [hσ, Iso.trans_hom, Iso.symm_hom, ← hU.isoSpec_hom_appTop,
      ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hρ]
  have h3 : (i ∣_ U).appTop =
      U.topIso.hom ≫ q ≫ (Scheme.ΓSpecIso (.of (Γ(X, U) ⧸ I))).inv ≫ ρ.hom.appTop := by
    rw [(Iso.eq_inv_comp σ).2 h2, hσ]
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc]
    rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  have hiso : IsIso (ρ.hom.appTop) :=
    ⟨ρ.inv.appTop, by rw [← Scheme.Hom.comp_appTop, ρ.inv_hom_id]; rfl,
      by rw [← Scheme.Hom.comp_appTop, ρ.hom_inv_id]; rfl⟩
  have hsq : (i ∣_ U).appTop ≫ (i ⁻¹ᵁ U).topIso.hom =
      U.topIso.hom ≫ i.appLE U (i ⁻¹ᵁ U) le_rfl := by
    rw [← Scheme.Hom.resLE_eq_morphismRestrict]
    exact ((AlgebraicGeometry.arrowResLEAppIso i U (i ⁻¹ᵁ U) le_rfl).hom.w).symm
  refine ⟨(Scheme.ΓSpecIso (.of (Γ(X, U) ⧸ I))).symm ≪≫ asIso (ρ.hom.appTop) ≪≫
    (i ⁻¹ᵁ U).topIso, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom]
  refine (cancel_epi U.topIso.hom).mp ?_
  rw [← hsq, h3]
  simp only [Category.assoc]

/-- The kernel of `Γ(X, U) ⟶ Γ(Z, i⁻¹U)` is `I`. -/
theorem ker_appLE_eq_of_affineModel :
    RingHom.ker (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom = I := by
  obtain ⟨γ, hγ⟩ := exists_iso_appLE_quotientMk i U hU I e he
  rw [ker_eq_comap_of_commSq (i.appLE U (i ⁻¹ᵁ U) le_rfl)
    (CommRingCat.ofHom (Ideal.Quotient.mk I)) (Iso.refl _) γ.symm
    (by rw [hγ]; simp)]
  simp

/-- The map `Γ(X, U) ⟶ Γ(Z, i⁻¹U)` is surjective. -/
theorem surjective_appLE_of_affineModel :
    Function.Surjective (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom := by
  obtain ⟨γ, hγ⟩ := exists_iso_appLE_quotientMk i U hU I e he
  exact surjective_of_commSq (i.appLE U (i ⁻¹ᵁ U) le_rfl)
    (CommRingCat.ofHom (Ideal.Quotient.mk I)) (Iso.refl _) γ.symm
    (by rw [hγ]; simp) Ideal.Quotient.mk_surjective

end AffineModel

section AffineModelExists

variable {Z X : Scheme.{u}}

/-- If `U` is an affine open of `X` and `i ∣_ U` is a closed immersion, then `pullback i U.ι ≅ Spec
(Γ(X, U) ⧸ I)` over `U ≅ Spec Γ(X, U)` for an ideal `I`. -/
theorem exists_affineModel_of_isClosedImmersion_restrict (i : Z ⟶ X) (U : X.Opens)
    (hU : IsAffineOpen U) (hcl : IsClosedImmersion (i ∣_ U)) :
    ∃ (I : Ideal Γ(X, U)) (e : pullback i U.ι ≅ Spec (.of (Γ(X, U) ⧸ I))),
      pullback.snd i U.ι ≫ hU.isoSpec.hom =
        e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  have : IsClosedImmersion (pullback.snd i U.ι ≫ hU.isoSpec.hom) := by
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict i U, Category.assoc]
    infer_instance
  exact IsClosedImmersion.Spec_iff.1 this

/-- If `U` is an affine open of `X` and `Z ×_X U ⟶ U`, as the restriction `i.resLE`, is a closed
immersion, then `pullback i U.ι ≅ Spec (Γ(X, U) ⧸ I)` over `U ≅ Spec Γ(X, U)` for an ideal `I`. -/
theorem exists_affineModel_of_resLE (i : Z ⟶ X) (U : X.Opens) (hU : IsAffineOpen U)
    (hcl : IsClosedImmersion (i.resLE U (i ⁻¹ᵁ U) le_rfl)) :
    ∃ (I : Ideal Γ(X, U)) (e : pullback i U.ι ≅ Spec (.of (Γ(X, U) ⧸ I))),
      pullback.snd i U.ι ≫ hU.isoSpec.hom =
        e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) :=
  exists_affineModel_of_isClosedImmersion_restrict i U hU
    (by rwa [Scheme.Hom.resLE_eq_morphismRestrict] at hcl)

/-- If `i` is a closed immersion and `U` an affine open of `X`, then `pullback i U.ι ≅ Spec (Γ(X, U)
⧸ I)` over `U ≅ Spec Γ(X, U)` for an ideal `I`. -/
theorem exists_affineModel (i : Z ⟶ X) [IsClosedImmersion i] (U : X.Opens)
    (hU : IsAffineOpen U) :
    ∃ (I : Ideal Γ(X, U)) (e : pullback i U.ι ≅ Spec (.of (Γ(X, U) ⧸ I))),
      pullback.snd i U.ι ≫ hU.isoSpec.hom =
        e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) :=
  exists_affineModel_of_isClosedImmersion_restrict i U hU
    (MorphismProperty.of_isPullback (isPullback_morphismRestrict i U).flip inferInstance)

end AffineModelExists

/-! ### Sections of the ideal sheaf -/

section IdealSheaf

variable {Z C : Scheme.{u}} (a : Z ⟶ C) (W : C.Opens)

/-- The ideal sheaf of a closed immersion of schemes is quasi-coherent. -/
instance isQuasicoherent_idealSheaf [IsClosedImmersion a] :
    SheafOfModules.IsQuasicoherent (R := C.ringCatSheaf)
      (DCAG.ClosedImmersion.idealSheaf a.toLRSHom.toShHom) :=
  inferInstanceAs
    ((kernel (SheafOfModules.unitToPushforwardObjUnit a.toRingCatSheafHom)).IsQuasicoherent)

/-- The ideal sheaf is the submodule of the structure sheaf whose sections are the kernels of the
maps on functions. -/
def idealSheafKerObjIso : DCAG.ClosedImmersion.idealSheaf a.toLRSHom.toShHom ≅
    SheafOfModules.kerObj (SheafOfModules.unitToPushforwardObjUnit a.toRingCatSheafHom) :=
  IsLimit.conePointUniqueUpToIso
    (kernelIsKernel (SheafOfModules.unitToPushforwardObjUnit a.toRingCatSheafHom))
    (SheafOfModules.kerIsLimit _)

/-- The sections of the ideal sheaf over an open are the kernel of the map on functions. -/
def idealSheafSectionsIso :
    (DCAG.ClosedImmersion.idealSheaf a.toLRSHom.toShHom).val.obj (op W) ≅
      ModuleCat.of Γ(C, W) (RingHom.ker (a.app W).hom) :=
  (_root_.SheafOfModules.evaluation _ (op W)).mapIso (idealSheafKerObjIso a)

/-- Let `a : Z ⟶ C` be a closed immersion and `W` an affine open with affine preimage such that
`Γ(C, W) ⟶ Γ(Z, a⁻¹W)` is surjective with kernel `I`. The sections over `a⁻¹W` of the pullback of
the ideal sheaf are `I / I²`. -/
def affineIdealPullbackIsoCotangent [IsClosedImmersion a]
    (hW : IsAffineOpen W) (hV : IsAffineOpen (a ⁻¹ᵁ W))
    (hsurj : Function.Surjective (a.app W).hom) :
    ((modulePushforward a.toLRSHom.toShHom).obj
        ((modulePullback a.toLRSHom.toShHom).obj
          (DCAG.ClosedImmersion.idealSheaf a.toLRSHom.toShHom))).val.obj (op W)
      ≅ ModuleCat.of Γ(C, W) (RingHom.ker (a.app W).hom).Cotangent := by
  have bc := AlgebraicGeometry.affinePullbackSectionsBaseChangeIso a
    (DCAG.ClosedImmersion.idealSheaf a.toLRSHom.toShHom) hW hV (le_refl (a ⁻¹ᵁ W))
  rw [Scheme.Hom.appLE_eq_app] at bc
  letI : Algebra Γ(C, W) Γ(Z, a ⁻¹ᵁ W) := (a.app W).hom.toAlgebra
  have lin := surjectiveTensorEquivQuotSMul (R := Γ(C, W)) (S := Γ(Z, a ⁻¹ᵁ W))
    hsurj (RingHom.ker (a.app W).hom)
  exact (ModuleCat.restrictScalars (a.app W).hom).mapIso
      (bc.symm ≪≫ (ModuleCat.extendScalars (a.app W).hom).mapIso (idealSheafSectionsIso a W))
    ≪≫ lin.toModuleIso

end IdealSheaf

end DCAG.Conormal
