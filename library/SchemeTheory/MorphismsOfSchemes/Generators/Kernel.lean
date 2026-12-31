/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Generators/Kernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Generators.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.Factorization
public import SchemeTheory.MorphismsOfSchemes.DiagonalQuotientPresentation.Basic

/-!
# The ideal of an affine open under a morphism

For a morphism of schemes `i : Z ⟶ X` and an affine open `V` of `X`, the kernel of `Γ(X, V) ⟶
Γ(pullback i V.ι, ⊤)` is the kernel of `i.app V`.

## Main results

* `DCAG.Conormal.Generators.presentationIdeal_eq_ker_app`: this statement.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Conormal.Generators

open DCAG.Conormal.AffineCotangent

/-- For an affine open `V` of `X`, the map on global sections of `pullback i V.ι ⟶ V ≅ Spec Γ(X, V)`
is `i.app V` followed by the isomorphism of the functions on `i⁻¹V` with those on the fibre product.
-/
theorem ΓSpecIso_inv_comp_appTop_eq' {Z X : Scheme.{u}} (i : Z ⟶ X) (V : X.Opens)
    (hV : IsAffineOpen V) :
    (Scheme.ΓSpecIso Γ(X, V)).inv ≫
        (Limits.pullback.snd i V.ι ≫ hV.isoSpec.hom).appTop =
      i.app V ≫ ((i ⁻¹ᵁ V).topIso.inv ≫ (pullbackRestrictIsoRestrict i V).hom.appTop) := by
  rw [Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_hom_appTop, Category.assoc,
    Iso.inv_hom_id_assoc, ← pullbackRestrictIsoRestrict_hom_morphismRestrict i V,
    Scheme.Hom.comp_appTop, ← Category.assoc,
    ← Scheme.Hom.resLE_eq_morphismRestrict i (U := V), Scheme.Hom.appTop,
    Scheme.Hom.resLE_app_top, ← Category.assoc, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp, Scheme.Hom.appLE_eq_app, Category.assoc]

/-- For an affine open `V` of `X`, the kernel of the map on global sections of `pullback i V.ι ⟶ V ≅
Spec Γ(X, V)` is the kernel of `i.app V`. -/
theorem presentationIdeal_eq_ker_app {Z X : Scheme.{u}} (i : Z ⟶ X) (V : X.Opens)
    (hV : IsAffineOpen V) :
    RingHom.ker ((Scheme.ΓSpecIso Γ(X, V)).inv ≫
        (Limits.pullback.snd i V.ι ≫ hV.isoSpec.hom).appTop).hom =
      RingHom.ker (i.app V).hom := by
  have hpb := DCAG.DiagonalPresentation.isIso_appTop_of_iso (pullbackRestrictIsoRestrict i V)
  rw [ΓSpecIso_inv_comp_appTop_eq' i V hV, CommRingCat.hom_comp,
    RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso
      ((i ⁻¹ᵁ V).topIso.inv ≫ (pullbackRestrictIsoRestrict i V).hom.appTop)).1]

end DCAG.Conormal.Generators
