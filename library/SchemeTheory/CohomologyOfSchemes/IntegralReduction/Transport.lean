/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IntegralReduction/Transport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel

/-!
# Restriction to an open, read on components, and transported through a direct image

The predicate that [Stacks, Tag 01YE] concludes asks for a morphism of module sheaves on `X`
that becomes invertible after restriction to an open neighbourhood of a point, while the
construction supplies such a morphism on a *closed subscheme* and pushes it forward. This file
is the dictionary that moves the invertibility across the direct image.

## Implementation notes

Both directions avoid comparing the two scalar actions on `Γ(M.restrict U.ι, V)` and
`Γ(M, U.ι ''ᵁ V)`, which is the usual difficulty with open immersions. The component of
`(Scheme.Modules.restrictFunctor U.ι).map φ` over `V` is literally the component of `φ` over
`U.ι ''ᵁ V` (`DCAG.AlgebraicGeometry.IdealPowerHomColimit.restrictFunctor_map_val_app`, proved
by `rfl`), and `AlgebraicGeometry.Scheme.Modules.Hom.app` lands in `AddCommGrpCat`, where the
base ring has already been forgotten — so the two module structures are never asked to agree and
no compiler escape is needed. The same remark applies to the direct image, whose components are
literally the components of the original morphism over preimages
(`AlgebraicGeometry.Scheme.Modules.pushforward_map_app`, also `rfl`).

Invertibility is assembled from and read off components by Mathlib's own
`AlgebraicGeometry.Scheme.Modules.Hom.isIso_iff_isIso_app`, which is stated at the `X.Modules`
spelling; stating these lemmas over `SheafOfModules X.ringCatSheaf` instead makes
`CategoryTheory.Functor.map_isIso` unreachable, `Scheme.Modules` being a `def`.

## References

* [Stacks Project, Tag 01YE](https://stacks.math.columbia.edu/tag/01YE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
universe u

namespace DCAG.AlgebraicGeometry.IntegralReduction

variable {X : Scheme.{u}}

/-- The image of the preimage of an open contained in `U` is that open again. -/
theorem ι_image_preimage_eq {U V : X.Opens} (hVU : V ≤ U) : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
  have h : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = U ⊓ V := by
    simp [Scheme.Hom.image_preimage_eq_opensRange_inf]
  rw [h, inf_eq_right.mpr hVU]

/-- **A morphism all of whose components over the opens inside `U` are invertible restricts to
an isomorphism over `U`.** -/
theorem isIso_restrictFunctor_map_of_forall_app {M N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) (h : ∀ V : X.Opens, V ≤ U → IsIso (φ.app V)) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ) :=
  Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun W ↦ h _ (U.ι_image_le W)

/-- **Conversely, a morphism that restricts to an isomorphism over `U` has an invertible
component over every open contained in `U`.** -/
theorem isIso_app_of_isIso_restrictFunctor_map {M N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) (h : IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ))
    (V : X.Opens) (hVU : V ≤ U) : IsIso (φ.app V) :=
  ι_image_preimage_eq hVU ▸ Scheme.Modules.Hom.isIso_iff_isIso_app.mp h (U.ι ⁻¹ᵁ V)

end DCAG.AlgebraicGeometry.IntegralReduction

end
