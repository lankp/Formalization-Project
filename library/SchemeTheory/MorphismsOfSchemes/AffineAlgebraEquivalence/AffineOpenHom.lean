/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineAlgebraEquivalence2/AffineOpenHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecRepresentability.Basic

/-!
# Morphisms of schemes landing in an affine open

For an affine open `U` of a scheme `Y`, the morphisms `c : Z ⟶ Y` with image in `U` correspond to
the ring maps `Γ(Y, U) ⟶ Γ(Z, ⊤)`.

## Main definitions

* `DCAG.AffineAlgebraEquivalence.ιTopIso`: the isomorphism `Γ(Y, U) ⟶ Γ(U, ⊤)`.
* `DCAG.AffineAlgebraEquivalence.liftToOpen`: the factorization of a morphism landing in `U` through
  `U`.
* `DCAG.AffineAlgebraEquivalence.homOfAppLE`: the morphism `Z ⟶ Y` of a ring map `Γ(Y, U) ⟶ Γ(Z,
  ⊤)`.

## Main results

* `DCAG.AffineAlgebraEquivalence.homOfAppLE_appLE`, `DCAG.AffineAlgebraEquivalence.eq_of_appLE_eq`:
  the map `c ↦ c.appLE U ⊤` is surjective and injective.

## References

* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.AffineAlgebraEquivalence

variable {Y Z : Scheme.{u}}

/-! ### Generalities on `appLE` -/

/-- The map `t.appLE ⊤ ⊤` is the map of `t` on global sections. -/
theorem appLE_top_top (t : Z ⟶ Y) (e : (⊤ : Z.Opens) ≤ t ⁻¹ᵁ ⊤) : t.appLE ⊤ ⊤ e = t.appTop :=
  t.appLE_eq_app

/-- Equal morphisms have equal maps on sections. -/
theorem appLE_congr_hom {c₁ c₂ : Z ⟶ Y} (hc : c₁ = c₂) {U : Y.Opens} {W : Z.Opens}
    (h₁ : W ≤ c₁ ⁻¹ᵁ U) (h₂ : W ≤ c₂ ⁻¹ᵁ U) : c₁.appLE U W h₁ = c₂.appLE U W h₂ := by
  subst hc; rfl

/-- The isomorphism from the sections of `Y` over an open `U` to the global sections of `U`. -/
noncomputable abbrev ιTopIso (U : Y.Opens) : Γ(Y, U) ⟶ Γ(U.toScheme, ⊤) :=
  U.ι.appLE U ⊤ U.ι_preimage_self.ge

/-- A morphism that factors through the open subscheme `U` lands in `U`. -/
theorem le_preimage_of_comp_ι {U : Y.Opens} (t : Z ⟶ U.toScheme) :
    (⊤ : Z.Opens) ≤ (t ≫ U.ι) ⁻¹ᵁ U := by
  rw [Scheme.Hom.comp_preimage, U.ι_preimage_self]
  exact le_top

/-- On sections over `U`, the composite of `t : Z ⟶ U` with the inclusion is `t` on global sections.
-/
theorem appLE_comp_ι {U : Y.Opens} (t : Z ⟶ U.toScheme) :
    (t ≫ U.ι).appLE U ⊤ (le_preimage_of_comp_ι t) = ιTopIso U ≫ t.appTop := by
  rw [← appLE_top_top t (by simp)]
  exact (Scheme.Hom.appLE_comp_appLE t U.ι U ⊤ ⊤ U.ι_preimage_self.ge _).symm

/-! ### Morphisms landing in an open -/

/-- The image of a morphism landing in `U` is contained in the image of the inclusion of `U`. -/
theorem range_le_range_ι {U : Y.Opens} {c : Z ⟶ Y} (h : (⊤ : Z.Opens) ≤ c ⁻¹ᵁ U) :
    Set.range c.base ⊆ Set.range U.ι.base := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨z, rfl⟩
  exact h (show z ∈ (⊤ : Z.Opens) from trivial)

/-- The factorization through the open subscheme `U` of a morphism landing in `U`. -/
noncomputable def liftToOpen {U : Y.Opens} (c : Z ⟶ Y)
    (h : (⊤ : Z.Opens) ≤ c ⁻¹ᵁ U) : Z ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι c (range_le_range_ι h)

/-- The factorization of `c` through `U`, followed by the inclusion, is `c`. -/
@[simp]
theorem liftToOpen_comp_ι {U : Y.Opens} (c : Z ⟶ Y) (h : (⊤ : Z.Opens) ≤ c ⁻¹ᵁ U) :
    liftToOpen c h ≫ U.ι = c :=
  IsOpenImmersion.lift_fac _ _ _

/-- On sections over `U`, a morphism landing in `U` is its factorization on global sections. -/
theorem appLE_eq_ιTopIso_comp {U : Y.Opens} (c : Z ⟶ Y) (h : (⊤ : Z.Opens) ≤ c ⁻¹ᵁ U) :
    c.appLE U ⊤ h = ιTopIso U ≫ (liftToOpen c h).appTop :=
  (appLE_congr_hom (liftToOpen_comp_ι c h).symm h (le_preimage_of_comp_ι _)).trans
    (appLE_comp_ι _)

/-! ### Morphisms landing in an affine open -/

/-- Two morphisms landing in an affine open `U` are equal if they agree on sections over `U`. -/
theorem eq_of_appLE_eq {U : Y.Opens} (hU : IsAffineOpen U) {c₁ c₂ : Z ⟶ Y}
    (h₁ : (⊤ : Z.Opens) ≤ c₁ ⁻¹ᵁ U) (h₂ : (⊤ : Z.Opens) ≤ c₂ ⁻¹ᵁ U)
    (h : c₁.appLE U ⊤ h₁ = c₂.appLE U ⊤ h₂) : c₁ = c₂ := by
  have : IsAffine U.toScheme := hU
  rw [appLE_eq_ιTopIso_comp c₁ h₁, appLE_eq_ιTopIso_comp c₂ h₂, cancel_epi] at h
  rw [← liftToOpen_comp_ι c₁ h₁, ← liftToOpen_comp_ι c₂ h₂, ext_of_isAffine h]

/-- The morphism `Z ⟶ Y` landing in the affine open `U` with the given map `Γ(Y, U) ⟶ Γ(Z, ⊤)`. -/
noncomputable def homOfAppLE {U : Y.Opens} (hU : IsAffineOpen U) (Z : Scheme.{u})
    (χ : Γ(Y, U) ⟶ Γ(Z, ⊤)) : Z ⟶ Y :=
  have : IsAffine U.toScheme := hU
  (DCAG.RelativeSpec.affineHomEquiv U.toScheme Z).symm (inv (ιTopIso U) ≫ χ) ≫ U.ι

/-- The morphism of a ring map `Γ(Y, U) ⟶ Γ(Z, ⊤)` lands in `U`. -/
theorem homOfAppLE_le_preimage {U : Y.Opens} (hU : IsAffineOpen U) (Z : Scheme.{u})
    (χ : Γ(Y, U) ⟶ Γ(Z, ⊤)) : (⊤ : Z.Opens) ≤ (homOfAppLE hU Z χ) ⁻¹ᵁ U :=
  le_preimage_of_comp_ι _

/-- On sections over `U`, the morphism `homOfAppLE hU Z χ` is `χ`. -/
@[simp]
theorem homOfAppLE_appLE {U : Y.Opens} (hU : IsAffineOpen U) (Z : Scheme.{u})
    (χ : Γ(Y, U) ⟶ Γ(Z, ⊤)) :
    (homOfAppLE hU Z χ).appLE U ⊤ (homOfAppLE_le_preimage hU Z χ) = χ := by
  have : IsAffine U.toScheme := hU
  calc (homOfAppLE hU Z χ).appLE U ⊤ (homOfAppLE_le_preimage hU Z χ)
      = ιTopIso U ≫ ((DCAG.RelativeSpec.affineHomEquiv U.toScheme Z).symm
          (inv (ιTopIso U) ≫ χ)).appTop := appLE_comp_ι _
    _ = χ := by
        rw [DCAG.RelativeSpec.affineHomEquiv_symm_appTop, IsIso.hom_inv_id_assoc]

end DCAG.AffineAlgebraEquivalence
