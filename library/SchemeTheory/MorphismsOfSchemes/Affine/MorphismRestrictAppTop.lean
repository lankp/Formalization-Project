/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Conormal/AffineSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Functions on the preimage of an affine open

## Main results

* `DCAG.Immersion.appLE_eq_ΓSpecIso_inv_comp_appTop`: for a morphism `f : Z ⟶ Y` and an affine open
  `V` of `Y`, the map `Γ(Y, V) ⟶ Γ(Z, f⁻¹V)` is the map on global sections of `f⁻¹V ⟶ V ≅ Spec Γ(Y,
  V)`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace DCAG.Immersion

/-- For an affine open `V` of `Y`, the map `Γ(Y, V) ⟶ Γ(Z, i'⁻¹V)` is the map on global sections of
`i'⁻¹V ⟶ V ≅ Spec Γ(Y, V)`. -/
theorem appLE_eq_ΓSpecIso_inv_comp_appTop {Z Y : Scheme.{u}} (i' : Z ⟶ Y) (V : Y.Opens)
    (hV : IsAffineOpen V) :
    i'.app V ≫ Z.presheaf.map (eqToHom (i' ⁻¹ᵁ V).ι_image_top).op =
      (Scheme.ΓSpecIso Γ(Y, V)).inv ≫ ((i' ∣_ V) ≫ hV.isoSpec.hom).appTop := by
  rw [Scheme.Hom.comp_appTop, hV.isoSpec_hom_appTop, ← Category.assoc, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp, Scheme.Opens.topIso_inv, morphismRestrict_appTop,
    Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map, Scheme.Hom.app_eq_appLE,
    Scheme.Hom.appLE_map]
  exact (Scheme.Hom.map_appLE' i' _ V.ι_image_top).symm

end DCAG.Immersion
