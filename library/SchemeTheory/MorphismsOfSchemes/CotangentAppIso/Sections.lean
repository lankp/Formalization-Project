/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CotangentAppIso/Sections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.CotangentAppIso.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.AffineModel
public import SchemeTheory.MorphismsOfSchemes.ConormalAffineShape.Shape
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sections of the conormal sheaf over an affine open

Let `i : Z ⟶ X` be an immersion and `V` an affine open of `X` whose preimage is `Spec (Γ(X, V) ⧸
I)`. The sections over `V` of the direct image of the conormal sheaf are `I / I²`.

## Main definitions

* `DCAG.Conormal.CotangentAppIso.restrictAffineModelIso`: for a morphism `j : A ⟶ B` and a module
  `ℳ` on `A` with `ℳ|_{j⁻¹V} ≅ (j ∣_ V)^* ℐ(j ∣_ V)`, the isomorphism of `(j_* ℳ)|_V` with the
  direct image of `k_* k^* ℐ(k)`, where `k : Spec (Γ(B, V) ⧸ I) ⟶ Spec Γ(B, V)`.
* `DCAG.Conormal.CotangentAppIso.affineSectionsIsoCotangent`: the isomorphism `Γ(V, j_* ℳ) ≅ I /
  I²`.
* `DCAG.Conormal.CotangentAppIso.conormalAffineSectionsIsoCotangent`: the same for the conormal
  sheaf of an immersion.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Conormal.CotangentAppIso

variable {A B : Scheme.{u}} (j : A ⟶ B) (M : A.Modules) (V : B.Opens) (hV : IsAffineOpen V)
  (I : Ideal Γ(B, V)) (e : Limits.pullback j V.ι ≅ Spec (.of (Γ(B, V) ⧸ I)))

/-- If `j⁻¹V ≅ Spec (Γ(B, V) ⧸ I)` over `V ≅ Spec Γ(B, V)`, then the inverse isomorphism followed by
`j ∣_ V` is `Spec (Γ(B, V) ⧸ I) ⟶ Spec Γ(B, V) ≅ V`. -/
theorem isoSpec_inv_comp_eq
    (he : Limits.pullback.snd j V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    ((pullbackRestrictIsoRestrict j V).symm ≪≫ e).inv ≫ (j ∣_ V) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ hV.isoSpec.inv := by
  rw [Iso.eq_comp_inv, Category.assoc,
    DCAG.Conormal.AffineShape.morphismRestrict_isoSpec_eq j V hV I e he,
    Iso.inv_hom_id_assoc]

/-- Let `V` be an affine open of `B` with `j⁻¹V ≅ Spec (Γ(B, V) ⧸ I)`, and `ℳ` a module on `A` with
`ℳ|_{j⁻¹V} ≅ (j ∣_ V)^* ℐ(j ∣_ V)`. The restriction of `j_* ℳ` to `V` is the direct image along
`Spec Γ(B, V) ≅ V` of `k_* k^* ℐ(k)`, where `k : Spec (Γ(B, V) ⧸ I) ⟶ Spec Γ(B, V)`. -/
noncomputable def restrictAffineModelIso
    (he : Limits.pullback.snd j V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (c : (Scheme.Modules.restrictFunctor (j ⁻¹ᵁ V).ι).obj M ≅
      (modulePullback (j ∣_ V).toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf (j ∣_ V).toLRSHom.toShHom)) :
    (Scheme.Modules.restrictFunctor V.ι).obj ((Scheme.Modules.pushforward j).obj M) ≅
      (Scheme.Modules.pushforward hV.isoSpec.inv).obj
        ((Scheme.Modules.pushforward
            (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj
          ((Scheme.Modules.pullback
              (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj
            (DCAG.ClosedImmersion.idealSheaf
              (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom))) :=
  (DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso j V).app M ≪≫
    (Scheme.Modules.pushforward (j ∣_ V)).mapIso
      (c ≪≫
        (Scheme.Modules.pullback (j ∣_ V)).mapIso
          (AffineCotangent.SourceTransport.idealSheafIsoAffineModelOfMorphismRestrict
            j V hV I e he) ≪≫
        ((DCAG.PullbackPseudofunctor.modulePullbackCompIso hV.isoSpec.hom.toLRSHom.toShHom
          (j ∣_ V).toLRSHom.toShHom).app _).symm ≪≫
        AffineShape.pullbackObjCongr
          (AffineShape.morphismRestrict_isoSpec_eq j V hV I e he) _ ≪≫
        (DCAG.PullbackPseudofunctor.modulePullbackCompIso
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom
          ((pullbackRestrictIsoRestrict j V).symm ≪≫ e).hom.toLRSHom.toShHom).app _ ≪≫
        (AffineShape.pullbackIsoPushforwardInv
          ((pullbackRestrictIsoRestrict j V).symm ≪≫ e)).app _) ≪≫
    (Scheme.Modules.pushforwardComp
      ((pullbackRestrictIsoRestrict j V).symm ≪≫ e).inv (j ∣_ V)).app _ ≪≫
    (Scheme.Modules.pushforwardCongr (isoSpec_inv_comp_eq j V hV I e he)).app _ ≪≫
    (Scheme.Modules.pushforwardComp
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) hV.isoSpec.inv).symm.app _

/-- Let `V` be an affine open of `B` with `j⁻¹V ≅ Spec (Γ(B, V) ⧸ I)`, and `ℳ` a module on `A` with
`ℳ|_{j⁻¹V} ≅ (j ∣_ V)^* ℐ(j ∣_ V)`. The sections of `j_* ℳ` over `V` are `I / I²`. -/
noncomputable def affineSectionsIsoCotangent
    (he : Limits.pullback.snd j V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (c : (Scheme.Modules.restrictFunctor (j ⁻¹ᵁ V).ι).obj M ≅
      (modulePullback (j ∣_ V).toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf (j ∣_ V).toLRSHom.toShHom)) :
    ((Scheme.Modules.pushforward j).obj M).val.obj (.op V) ≅
      ModuleCat.of Γ(B, V) I.Cotangent :=
  sectionsRestrictTopIso _ V ≪≫
    (ModuleCat.restrictScalars V.topIso.inv.hom).mapIso
      ((SheafOfModules.evaluation V.toScheme.ringCatSheaf (.op ⊤)).mapIso
        (restrictAffineModelIso j M V hV I e he c)) ≪≫
    isoSpecPushforwardTopSectionsIso V hV _ ≪≫
    (DCAG.Conormal.AffineModel.exists_idealSheafΓIsoCotangent Γ(B, V) I).choose

/-- Let `i : Z ⟶ X` be an immersion and `V` an affine open of `X` with `i⁻¹V ≅ Spec (Γ(X, V) ⧸ I)`.
The sections over `V` of the direct image of the conormal sheaf are `I / I²` ([Stacks, Tag 01R3]).
-/
@[ega "IV 16.1.2" "special case",
  sga "5 III 6.8" "partial",
  sga "6 0 2.1" "partial",
  sga "6 VII 1.6",
  sga "7 VI 4.7" "special case"]
noncomputable def conormalAffineSectionsIsoCotangent {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsImmersion i] (V : X.Opens) (hV : IsAffineOpen V) (I : Ideal Γ(X, V))
    (e : Limits.pullback i V.ι ≅ Spec (.of (Γ(X, V) ⧸ I)))
    (he : Limits.pullback.snd i V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    ((modulePushforward i.toLRSHom.toShHom).obj
      (DCAG.Conormal.conormalSheaf i)).val.obj (.op V) ≅
        ModuleCat.of Γ(X, V) I.Cotangent :=
  affineSectionsIsoCotangent i (DCAG.Conormal.conormalSheaf i) V hV I e he
    (AffineShape.conormalSheafRestrictIsoOfLe i i.coborderRange i.liftCoborder
      i.liftCoborder_ι V (AffineCotangent.le_coborderRange_of_isoSpecQuotient i V hV I e he))

end DCAG.Conormal.CotangentAppIso
