/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IntegralReduction/Transport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Isomorphisms over an open subscheme

A morphism of modules is an isomorphism on the open subscheme `U` if and only if it is bijective on
the sections over every open contained in `U`.

## Main results

* `DCAG.AlgebraicGeometry.IntegralReduction.isIso_restrictFunctor_map_of_forall_app`,
  `DCAG.AlgebraicGeometry.IntegralReduction.isIso_app_of_isIso_restrictFunctor_map`: the two
  implications.

## References

* [Stacks Project, Tag 01YE](https://stacks.math.columbia.edu/tag/01YE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
universe u

namespace DCAG.AlgebraicGeometry.IntegralReduction

variable {X : Scheme.{u}}

/-- Let `V ⊆ U` be opens.  The image in `X` of the inverse image of `V` in `U` is `V`. -/
theorem ι_image_preimage_eq {U V : X.Opens} (hVU : V ≤ U) : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
  have h : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = U ⊓ V := by
    simp [Scheme.Hom.image_preimage_eq_opensRange_inf]
  rw [h, inf_eq_right.mpr hVU]

/-- A morphism of modules which is an isomorphism on the sections over every open contained in `U`
is an isomorphism on the open subscheme `U`. -/
theorem isIso_restrictFunctor_map_of_forall_app {M N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) (h : ∀ V : X.Opens, V ≤ U → IsIso (φ.app V)) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ) :=
  Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun W ↦ h _ (U.ι_image_le W)

/-- A morphism of modules which is an isomorphism on the open subscheme `U` is an isomorphism on the
sections over every open contained in `U`. -/
theorem isIso_app_of_isIso_restrictFunctor_map {M N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) (h : IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ))
    (V : X.Opens) (hVU : V ≤ U) : IsIso (φ.app V) :=
  ι_image_preimage_eq hVU ▸ Scheme.Modules.Hom.isIso_iff_isIso_app.mp h (U.ι ⁻¹ᵁ V)

end DCAG.AlgebraicGeometry.IntegralReduction

end
