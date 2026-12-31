/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiAffineFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfae
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffineStability
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.AffineOpenHom

/-!
# Global sections of quasi-affine schemes and flat base change

## Main results

* `AlgebraicGeometry.isQuasiAffineHom_iff_toSpecΓ`: a morphism `X ⟶ S` to an affine scheme is
  quasi-affine if and only if `X ⟶ Spec Γ(X, ⊤)` is a quasi-compact open immersion.
* `AlgebraicGeometry.isPushout_appTop_of_flat`: for affine schemes `S` and `T`, a flat morphism `T ⟶
  S` and a quasi-compact and quasi-separated `X` over `S`, the ring of global sections of `X ×_S T`
  is `Γ(X, ⊤) ⊗ Γ(T, ⊤)` over `Γ(S, ⊤)`.

## References

* [Stacks Project, Tag 01SM](https://stacks.math.columbia.edu/tag/01SM)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-! ### Quasi-affine morphisms to an affine scheme -/

/-- **Stacks 01SM, (4), over an affine base.** A morphism from `X` to an affine scheme is
quasi-affine if and only if `X ⟶ Spec Γ(X, ⊤)` is a quasi-compact open immersion. -/
@[stacks 01SM "(4) over an affine base", ega "II 5.1.6" "(a)<=>(b), affine base", ega "II 5.1.8"]
theorem isQuasiAffineHom_iff_toSpecΓ [IsAffine S] (f : X ⟶ S) :
    IsQuasiAffineHom f ↔ IsOpenImmersion X.toSpecΓ ∧ QuasiCompact X.toSpecΓ := by
  rw [isQuasiAffineHom_iff_isQuasiAffine f]
  refine ⟨fun hX ↦ have := hX; ⟨inferInstance, inferInstance⟩, fun ⟨hi, hc⟩ ↦ ?_⟩
  have := hc
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace X.toSpecΓ
  have : IsImmersion X.toSpecΓ := have := hi; inferInstance
  constructor

/-! ### Flat base change -/

/-- Let `Y = X ×_S T` with `S` and `T` affine, `T ⟶ S` flat and `X` quasi-compact and
quasi-separated. Then `Γ(Y, ⊤) = Γ(X, ⊤) ⊗ Γ(T, ⊤)` over `Γ(S, ⊤)` (Stacks 02KH in degree zero). -/
@[ega "III 1.4.15" "q=0, F=O_X, affine base",
  sga "3 XV 4.7" "special case",
  sga "7 VII 1.3.8" "special case"]
theorem isPushout_appTop_of_flat {Y T : Scheme.{u}} {π : X ⟶ S} {g : T ⟶ S} {p : Y ⟶ X}
    {q : Y ⟶ T} (H : IsPullback p q π g) [IsAffine S] [IsAffine T] [Flat g]
    [CompactSpace X] [QuasiSeparatedSpace X] :
    IsPushout π.appTop g.appTop p.appTop q.appTop := by
  have h₁ : (⊤ : T.Opens) ≤ g ⁻¹ᵁ (⊤ : S.Opens) := le_top
  have h₂ : (⊤ : X.Opens) ≤ π ⁻¹ᵁ (⊤ : S.Opens) := le_top
  have h₃ : (⊤ : Y.Opens) = p ⁻¹ᵁ (⊤ : X.Opens) ⊓ q ⁻¹ᵁ (⊤ : T.Opens) := by simp
  have hiso := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H h₁ h₂ h₃
    (isAffineOpen_top S) (isAffineOpen_top T) isCompact_univ isQuasiSeparated_univ
  have h := (isIso_pushoutSection_iff H h₁ h₂ h₃).1 hiso
  rwa [DCAG.AffineAlgebraEquivalence.appLE_top_top,
    DCAG.AffineAlgebraEquivalence.appLE_top_top,
    DCAG.AffineAlgebraEquivalence.appLE_top_top,
    DCAG.AffineAlgebraEquivalence.appLE_top_top] at h



end AlgebraicGeometry

end
