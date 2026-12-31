/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Locality/Hxy.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Locality.Model
public import SchemeTheory.MorphismsOfSchemes.Generators.Basic

/-!
# The class of a section of the ideal sheaf over an affine open

Let `i : Z ⟶ X` be an immersion and `V` an affine open of `X` with `i⁻¹V ≅ Spec (Γ(X, V) ⧸ I)`. A
section of the ideal sheaf of `i` over `V` with image `a ∈ I` gives the class of `a` in `I / I²`.

## Main results

* `DCAG.ConormalLocality.image_restrictIdealSectionTop_eq_isoSpec`: the image in the structure sheaf
  of the restriction to `V` of a section of the ideal sheaf.
* `DCAG.ConormalLocality.conormalAffineSectionsIsoCotangent_apply_of_image`: the statement on
  classes.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.ConormalLocality

/-- Let `V` be an affine open of `X`. If a section of the ideal sheaf of `i` over `V` has image `a`
in the structure sheaf, then its restriction to the scheme `V` has as image the function `a` on
`Spec Γ(X, V) ≅ V`. -/
theorem image_restrictIdealSectionTop_eq_isoSpec {Z X : Scheme.{u}} (i : Z ⟶ X) (V : X.Opens)
    (hV : IsAffineOpen V)
    (I : Ideal Γ(X, V)) (a : I)
    (x₀ : (DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom).val.obj (.op V))
    (hx₀ : ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom i.toLRSHom.toShHom))).val.app (.op V)).hom x₀ = (a : Γ(X, V))) :
    ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom (i ∣_ V).toLRSHom.toShHom))).val.app (.op ⊤)).hom
        (DCAG.Conormal.Generators.restrictIdealSectionTop i V x₀) =
      ((SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom hV.isoSpec.hom.toLRSHom.toShHom)).val.app (.op ⊤)).hom
        ((Scheme.ΓSpecIso Γ(X, V)).inv (a : Γ(X, V))) := by
  refine Eq.trans (DCAG.Conormal.Generators.image_restrictIdealSectionTop i V x₀) ?_
  rw [hx₀]
  have h2 : ((SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom hV.isoSpec.hom.toLRSHom.toShHom)).val.app (.op ⊤)).hom
      ((Scheme.ΓSpecIso Γ(X, V)).inv (a : Γ(X, V))) =
      (hV.isoSpec.hom.appTop).hom ((Scheme.ΓSpecIso Γ(X, V)).inv (a : Γ(X, V))) := rfl
  rw [h2, IsAffineOpen.isoSpec_hom_appTop, CommRingCat.comp_apply]
  exact congrArg V.topIso.inv.hom
    ((Scheme.ΓSpecIso Γ(X, V)).inv_hom_id_apply (a : Γ(X, V))).symm

/-- Let `i : Z ⟶ X` be an immersion, `V` an affine open of `X` with `i⁻¹V ≅ Spec (Γ(X, V) ⧸ I)`, and
`x₀` a section of the ideal sheaf of `i` over `V` with image `a ∈ I`. If a section `y₀` of
`ℐ(i.liftCoborder)` over `V` has the same image in the structure sheaf as `x₀`, then the isomorphism
with `I / I²` takes the section of the conormal sheaf given by `y₀` to the class of `a`. -/
theorem conormalAffineSectionsIsoCotangent_apply_of_image {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsImmersion i] (V : X.Opens) (hV : IsAffineOpen V) (I : Ideal Γ(X, V))
    (e : Limits.pullback i V.ι ≅ Spec (.of (Γ(X, V) ⧸ I)))
    (he : Limits.pullback.snd i V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (hVeq : i ⁻¹ᵁ V = i.liftCoborder ⁻¹ᵁ (i.coborderRange.ι ⁻¹ᵁ V))
    (a : I)
    (y₀ : (DCAG.ClosedImmersion.idealSheaf i.liftCoborder.toLRSHom.toShHom).val.obj
      (.op (i.coborderRange.ι ⁻¹ᵁ V)))
    (x₀ : (DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom).val.obj (.op V))
    (hx₀ : ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom i.toLRSHom.toShHom))).val.app (.op V)).hom x₀ = (a : Γ(X, V)))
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
            (i ∣_ V).toLRSHom.toShHom))).val.app (.op ⊤)).hom
            (DCAG.Conormal.Generators.restrictIdealSectionTop i V x₀))) :
    (DCAG.Conormal.CotangentAppIso.conormalAffineSectionsIsoCotangent
          i V hV I e he).hom.hom
        (((DCAG.Conormal.conormalSheaf i).val.map (eqToHom hVeq).op).hom
          (((DCAG.Conormal.conormalQuotientMap i i.coborderRange i.liftCoborder
            i.liftCoborder_ι).val.app (.op (i.coborderRange.ι ⁻¹ᵁ V))).hom y₀)) =
      I.toCotangent a :=
  conormalAffineSectionsIsoCotangent_apply_of_mem i V hV I e he hVeq a y₀
    (DCAG.Conormal.Generators.restrictIdealSectionTop i V x₀) hy
    (image_restrictIdealSectionTop_eq_isoSpec i V hV I a x₀ hx₀)

end DCAG.ConormalLocality
