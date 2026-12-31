/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DiagonalDerivation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.DiagonalConormal.Retraction

/-!
# The difference of two retractions on sections

Let `r₁`, `r₂ : P ⟶ Z` be morphisms of schemes. The map `b ↦ r₂^♯ b - r₁^♯ b` on sections is
additive, satisfies a Leibniz rule, vanishes on sections from a scheme over which `r₁` and `r₂`
agree, and commutes with restriction.

## Main definitions

* `DCAG.DiagonalDerivation.delta`: the section `r₂^♯ b - r₁^♯ b`.

## Main results

* `DCAG.DiagonalDerivation.delta_mul`: the Leibniz rule.
* `DCAG.DiagonalDerivation.delta_appLE_eq_zero`: the vanishing.
* `DCAG.DiagonalDerivation.delta_restrict`: the restriction.

## References

* [Stacks Project, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.DiagonalDerivation

section TwoRetractions

variable {Z P : Scheme.{u}} (g : Z ⟶ P) (r₁ r₂ : P ⟶ Z) (U : Z.Opens) (W : P.Opens)
  (h₁ : W ≤ r₁ ⁻¹ᵁ U) (h₂ : W ≤ r₂ ⁻¹ᵁ U)

/-- For opens `U` of `Z` and `W ≤ r₁⁻¹U ⊓ r₂⁻¹U` of `P` and a section `b` of `𝒪_Z` over `U`, the
section `r₂^♯ b - r₁^♯ b` of `𝒪_P` over `W`. -/
noncomputable def delta (b : Γ(Z, U)) : Γ(P, W) :=
  (r₂.appLE U W h₂).hom b - (r₁.appLE U W h₁).hom b

/-- The definition of `delta`. -/
theorem delta_eq (b : Γ(Z, U)) :
    delta r₁ r₂ U W h₁ h₂ b = (r₂.appLE U W h₂).hom b - (r₁.appLE U W h₁).hom b :=
  rfl

/-- The map `delta` is additive. -/
theorem delta_add (b b' : Γ(Z, U)) :
    delta r₁ r₂ U W h₁ h₂ (b + b') =
      delta r₁ r₂ U W h₁ h₂ b + delta r₁ r₂ U W h₁ h₂ b' := by
  simp only [delta_eq, map_add]
  ring

/-- The Leibniz rule `δ(b b') = r₂^♯ b · δ(b') + r₁^♯ b' · δ(b)`. -/
theorem delta_mul (b b' : Γ(Z, U)) :
    delta r₁ r₂ U W h₁ h₂ (b * b') =
      (r₂.appLE U W h₂).hom b * delta r₁ r₂ U W h₁ h₂ b' +
        (r₁.appLE U W h₁).hom b' * delta r₁ r₂ U W h₁ h₂ b := by
  simp only [delta_eq, map_mul]
  ring

/-- If `r₁ ≫ k = r₂ ≫ k`, then `delta` vanishes on sections pulled back along `k`. -/
theorem delta_appLE_eq_zero {T : Scheme.{u}} (k : Z ⟶ T) (hk : r₁ ≫ k = r₂ ≫ k) (O : T.Opens)
    (hO : U ≤ k ⁻¹ᵁ O) (a : Γ(T, O)) :
    delta r₁ r₂ U W h₁ h₂ ((k.appLE O U hO).hom a) = 0 := by
  have p₁ : W ≤ (r₁ ≫ k) ⁻¹ᵁ O := h₁.trans (r₁.preimage_mono hO)
  have p₂ : W ≤ (r₂ ≫ k) ⁻¹ᵁ O := h₂.trans (r₂.preimage_mono hO)
  have key : (r₁.appLE U W h₁).hom ((k.appLE O U hO).hom a) =
      (r₂.appLE U W h₂).hom ((k.appLE O U hO).hom a) :=
    calc (r₁.appLE U W h₁).hom ((k.appLE O U hO).hom a)
        = ((k.appLE O U hO ≫ r₁.appLE U W h₁).hom) a := rfl
      _ = ((r₁ ≫ k).appLE O W p₁).hom a :=
            congr($(Scheme.Hom.appLE_comp_appLE r₁ k O U W hO h₁) a)
      _ = ((r₂ ≫ k).appLE O W p₂).hom a :=
            congr($(DCAG.DiagonalConormal.appLE_congr hk O W p₁ p₂) a)
      _ = ((k.appLE O U hO ≫ r₂.appLE U W h₂).hom) a :=
            (congr($(Scheme.Hom.appLE_comp_appLE r₂ k O U W hO h₂) a)).symm
      _ = (r₂.appLE U W h₂).hom ((k.appLE O U hO).hom a) := rfl
  rw [delta_eq, ← key, sub_self]

/-- The map `delta` commutes with restriction in `Z` and `P`. -/
theorem delta_restrict (U' : Z.Opens) (hU' : U' ≤ U) (W' : P.Opens) (hW' : W' ≤ W)
    (h₁' : W' ≤ r₁ ⁻¹ᵁ U') (h₂' : W' ≤ r₂ ⁻¹ᵁ U') (b : Γ(Z, U)) :
    (P.presheaf.map (homOfLE hW').op).hom (delta r₁ r₂ U W h₁ h₂ b) =
      delta r₁ r₂ U' W' h₁' h₂' ((Z.presheaf.map (homOfLE hU').op).hom b) := by
  have key : ∀ (r : P ⟶ Z) (hr : W ≤ r ⁻¹ᵁ U) (hr' : W' ≤ r ⁻¹ᵁ U'),
      (P.presheaf.map (homOfLE hW').op).hom ((r.appLE U W hr).hom b) =
        (r.appLE U' W' hr').hom ((Z.presheaf.map (homOfLE hU').op).hom b) := by
    intro r hr hr'
    have hW'' : W' ≤ r ⁻¹ᵁ U := hr'.trans (r.preimage_mono hU')
    calc (P.presheaf.map (homOfLE hW').op).hom ((r.appLE U W hr).hom b)
        = ((r.appLE U W hr ≫ P.presheaf.map (homOfLE hW').op).hom) b := rfl
      _ = ((r.appLE U W' hW'').hom) b :=
            congr($(Scheme.Hom.appLE_map r hr (homOfLE hW').op) b)
      _ = ((Z.presheaf.map (homOfLE hU').op ≫ r.appLE U' W' hr').hom) b :=
            (congr($(Scheme.Hom.map_appLE r hr' (homOfLE hU').op) b)).symm
      _ = (r.appLE U' W' hr').hom ((Z.presheaf.map (homOfLE hU').op).hom b) := rfl
  rw [delta_eq, delta_eq, map_sub, key r₂ h₂ h₂', key r₁ h₁ h₁']

end TwoRetractions

end DCAG.DiagonalDerivation
