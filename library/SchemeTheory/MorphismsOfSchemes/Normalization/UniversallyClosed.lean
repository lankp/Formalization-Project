/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/SteinFactorization/UniversallyClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.Tags.StacksAttribute

/-!
# Functions on the source of a universally closed morphism

Let `f : X ⟶ S` be universally closed and `U` an affine open of `S`.

## Main results

* `AlgebraicGeometry.isIntegral_app_of_universallyClosed`: the ring `Γ(X, f⁻¹U)` is integral over
  `Γ(S, U)`.
* `AlgebraicGeometry.Scheme.Hom.isIso_toNormalization_app`: if `f` is quasi-separated, `Γ(X, f⁻¹U)`
  is the ring of functions on the normalization of `S` in `X` over `U`.

## References

* [Stacks Project, Tag 03GQ](https://stacks.math.columbia.edu/tag/03GQ)
* [Stacks Project, Tag 035H](https://stacks.math.columbia.edu/tag/035H)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- For a universally closed morphism `f : X ⟶ S` and an affine open `U` of `S`, the ring `Γ(X,
f⁻¹U)` is integral over `Γ(S, U)` ([Stacks, Tag 03GQ]). -/
@[stacks 03GQ "integrality of the pushed-forward structure sheaf"]
theorem isIntegral_app_of_universallyClosed (f : X ⟶ S) [UniversallyClosed f] {U : S.Opens}
    (hU : IsAffineOpen U) : RingHom.IsIntegral (f.app U).hom := by
  have _ : IsAffine U.toScheme := hU
  have _ : UniversallyClosed (f.resLE U (f ⁻¹ᵁ U) le_rfl) := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    infer_instance
  have _ : (RingHom.toMorphismProperty RingHom.IsIntegral).RespectsIso :=
    RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.isIntegral_respectsIso
  have hLE : RingHom.IsIntegral (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom :=
    (MorphismProperty.arrow_mk_iso_iff
      (RingHom.toMorphismProperty RingHom.IsIntegral)
      (arrowResLEAppIso f U (f ⁻¹ᵁ U) le_rfl)).mp
      (isIntegral_appTop_of_universallyClosed _)
  rwa [f.appLE_eq_app] at hLE

namespace Scheme.Hom

/-- For a universally closed quasi-separated morphism `f : X ⟶ S` and an affine open `U` of `S`, the
map from `X` to the normalization of `S` in `X` is an isomorphism on functions over `U`. -/
theorem isIso_toNormalization_app (f : X ⟶ S) [UniversallyClosed f] [QuasiSeparated f]
    {U : S.Opens} (hU : IsAffineOpen U) :
    IsIso (f.toNormalization.app (f.fromNormalization ⁻¹ᵁ U)) := by
  let _ : Algebra Γ(S, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  have : Algebra.IsIntegral Γ(S, U) Γ(X, f ⁻¹ᵁ U) := by
    rw [← algebraMap_isIntegral_iff, RingHom.algebraMap_toAlgebra]
    exact isIntegral_app_of_universallyClosed f hU
  have hval : IsIso (CommRingCat.ofHom
      (Subalgebra.val (integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U))).toRingHom) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, Algebra.IsIntegral.isIntegral x⟩, rfl⟩⟩
  have e₂ : f ⁻¹ᵁ U = f.toNormalization ⁻¹ᵁ (f.fromNormalization ⁻¹ᵁ U) := by
    simp [← Scheme.Hom.comp_preimage]
  have key : IsIso (f.toNormalization.appLE (f.fromNormalization ⁻¹ᵁ U) (f ⁻¹ᵁ U) e₂.le) := by
    rw [← f.normalizationObjIso_hom_val hU]
    infer_instance
  rw [Scheme.Hom.app_eq_appLE]
  exact (Scheme.Hom.appLE_congr _ _ rfl e₂ (fun g ↦ IsIso g)).mp key

end Scheme.Hom

end AlgebraicGeometry
