/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Locality/Sections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Locality.Basic

/-!
# The class of a section of the ideal sheaf of an immersion

Let `i : Z ⟶ X` be an immersion and `V` an affine open of `X` with `i⁻¹V ≅ Spec (Γ(X, V) ⧸ I)`. The
isomorphism of the sections of the conormal sheaf over `V` with `I / I²` takes the section given by
`a ∈ I` to the class of `a`.

## Main results

* `DCAG.ConormalLocality.conormalAffineSectionsIsoCotangent_apply`: this statement, with sections of
  the three ideal sheaves given by `a`.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.ConormalLocality

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]

/-- Let `i : Z ⟶ X` be an immersion, `V` an affine open of `X` with `i⁻¹V ≅ Spec (Γ(X, V) ⧸ I)`, and
`a ∈ I`. If the sections `y₀` of `ℐ(i.liftCoborder)`, `y` of `ℐ(i ∣_ V)` and `x` of the ideal sheaf
of `Spec (Γ(X, V) ⧸ I)` all have image `a` in the structure sheaf, then the isomorphism with `I /
I²` takes the section of the conormal sheaf given by `y₀` to the class of `a`. -/
theorem conormalAffineSectionsIsoCotangent_apply
    (V : X.Opens) (hV : IsAffineOpen V) (I : Ideal Γ(X, V))
    (e : Limits.pullback i V.ι ≅ Spec (.of (Γ(X, V) ⧸ I)))
    (he : Limits.pullback.snd i V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (hVeq : i ⁻¹ᵁ V = i.liftCoborder ⁻¹ᵁ (i.coborderRange.ι ⁻¹ᵁ V))
    (a : I)
    (x : Γ(DCAG.ClosedImmersion.idealSheaf
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom, ⊤))
    (y₀ : (DCAG.ClosedImmersion.idealSheaf i.liftCoborder.toLRSHom.toShHom).val.obj
      (.op (i.coborderRange.ι ⁻¹ᵁ V)))
    (y : (DCAG.ClosedImmersion.idealSheaf (i ∣_ V).toLRSHom.toShHom).val.obj (.op ⊤))
    (hy : ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom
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
            (i ∣_ V).toLRSHom.toShHom))).val.app (.op ⊤)).hom y))
    (hxy : ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
            (structureSheafHom (i ∣_ V).toLRSHom.toShHom))).val.app (.op ⊤)).hom y =
          ((SheafOfModules.unitToPushforwardObjUnit
              (structureSheafHom hV.isoSpec.hom.toLRSHom.toShHom)).val.app (.op ⊤)).hom
            (((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
              (structureSheafHom
                (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom)
                )).val.app (.op ⊤)).hom x))
    (hax : ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom
            (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom)
            )).val.app (.op ⊤)).hom x =
      (Scheme.ΓSpecIso Γ(X, V)).inv (a : Γ(X, V))) :
    (DCAG.Conormal.CotangentAppIso.conormalAffineSectionsIsoCotangent
          i V hV I e he).hom.hom
        (((DCAG.Conormal.conormalSheaf i).val.map (eqToHom hVeq).op).hom
          (((DCAG.Conormal.conormalQuotientMap i i.coborderRange i.liftCoborder
            i.liftCoborder_ι).val.app (.op (i.coborderRange.ι ⁻¹ᵁ V))).hom y₀)) =
      I.toCotangent a :=
  DCAG.Conormal.CotangentAppIsoGenerator.affineSectionsIsoCotangent_apply
    i (DCAG.Conormal.conormalSheaf i) V hV I e he
    (DCAG.Conormal.AffineShape.conormalSheafRestrictIsoOfLe i i.coborderRange i.liftCoborder
      i.liftCoborder_ι V
      (DCAG.Conormal.AffineCotangent.le_coborderRange_of_isoSpecQuotient i V hV I e he))
    a x y _ hxy hax
    (conormalSheafRestrictIsoOfLe_unit_app_top i i.coborderRange i.liftCoborder i.liftCoborder_ι V
      (DCAG.Conormal.AffineCotangent.le_coborderRange_of_isoSpecQuotient i V hV I e he)
      hVeq y₀ y hy)

end DCAG.ConormalLocality
