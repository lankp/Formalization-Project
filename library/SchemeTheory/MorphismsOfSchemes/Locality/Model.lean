/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Locality/Model.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Locality.Sections
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.AffineModel

/-!
# The section of the ideal sheaf of `Spec (R ⧸ I)` given by an element

Every `a ∈ I` is the image of a global section of the ideal sheaf of `Spec (R ⧸ I) ⟶ Spec R`.

## Main results

* `DCAG.ConormalLocality.exists_idealSheafSection`: this statement.
* `DCAG.ConormalLocality.conormalAffineSectionsIsoCotangent_apply_of_mem`: the class in `I / I²` of
  the section of the conormal sheaf given by `a`, without the choice of a section on `Spec Γ(X, V)`.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.ClosedImmersion.IdealSheafAffine

universe u

namespace DCAG.ConormalLocality

/-- For an ideal `I` of a commutative ring `R` and `a ∈ I`, there is a global section of the ideal
sheaf of `Spec (R ⧸ I) ⟶ Spec R` with image `a` in the structure sheaf. -/
theorem exists_idealSheafSection (R : CommRingCat.{u}) (I : Ideal R) (a : I) :
    ∃ x : (DCAG.ClosedImmersion.idealSheaf
        (Spec.map (quotHom I)).toLRSHom.toShHom).val.obj (.op ⊤),
      ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom (Spec.map (quotHom I)).toLRSHom.toShHom))).val.app (.op ⊤)).hom x =
        (Scheme.ΓSpecIso R).inv (a : R) := by
  obtain ⟨e, he⟩ := exists_tilde_iso_kernel_quotUnitHom I
  refine ⟨(e.hom.val.app (.op ⊤)).hom (tilde.toOpen (ModuleCat.of R I) ⊤ a), ?_⟩
  refine Eq.trans (ConcreteCategory.congr_hom (congr($(he).val.app (.op ⊤)))
    ((tilde.toOpen (ModuleCat.of R I) ⊤).hom a)) ?_
  exact congr($(tilde.toOpen_map_app (ModuleCat.ofHom (Submodule.subtype I)) ⊤).hom a)

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]

/-- Let `i : Z ⟶ X` be an immersion, `V` an affine open of `X` with `i⁻¹V ≅ Spec (Γ(X, V) ⧸ I)`, and
`a ∈ I`. If sections `y₀` of `ℐ(i.liftCoborder)` and `y` of `ℐ(i ∣_ V)` have image `a` in the
structure sheaf, then the isomorphism with `I / I²` takes the section of the conormal sheaf given by
`y₀` to the class of `a`. -/
theorem conormalAffineSectionsIsoCotangent_apply_of_mem
    (V : X.Opens) (hV : IsAffineOpen V) (I : Ideal Γ(X, V))
    (e : Limits.pullback i V.ι ≅ Spec (.of (Γ(X, V) ⧸ I)))
    (he : Limits.pullback.snd i V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (hVeq : i ⁻¹ᵁ V = i.liftCoborder ⁻¹ᵁ (i.coborderRange.ι ⁻¹ᵁ V))
    (a : I)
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
            ((Scheme.ΓSpecIso Γ(X, V)).inv (a : Γ(X, V)))) :
    (DCAG.Conormal.CotangentAppIso.conormalAffineSectionsIsoCotangent
          i V hV I e he).hom.hom
        (((DCAG.Conormal.conormalSheaf i).val.map (eqToHom hVeq).op).hom
          (((DCAG.Conormal.conormalQuotientMap i i.coborderRange i.liftCoborder
            i.liftCoborder_ι).val.app (.op (i.coborderRange.ι ⁻¹ᵁ V))).hom y₀)) =
      I.toCotangent a := by
  obtain ⟨x, hax⟩ := exists_idealSheafSection Γ(X, V) I a
  exact conormalAffineSectionsIsoCotangent_apply i V hV I e he hVeq a x y₀ y hy
    (hxy.trans (congrArg _ hax.symm)) hax

end DCAG.ConormalLocality
