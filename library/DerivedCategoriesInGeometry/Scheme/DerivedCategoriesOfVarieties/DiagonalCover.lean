/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/DiagonalResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Perfect.DiagonalResolution
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.ExternalTensorResolution

/-!
# Coherent modules on `X ×_R X` are covered by external tensor products

Let `R` be a Noetherian ring and `X` a scheme of finite type over `R` with the resolution property.
Every coherent module on `X ×_R X` is a quotient of `ℰ ⊠ 𝒢 = pr₁^*ℰ ⊗ pr₂^*𝒢` for finite locally
free modules `ℰ` and `𝒢` on `X`.

## Main results

* `AlgebraicGeometry.nonempty_externalTensorCover`: this statement.

## References

* [Stacks Project, Tag 0FZ0](https://stacks.math.columbia.edu/tag/0FZ0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (R : Type u) [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f] [QuasiCompact f] [HasResolutionProperty X]

/-- A coherent module on `X ×_R X` is a quotient of an external tensor product of finite locally
free modules on `X` ([Stacks, Tag 0FZ0] for two equal factors). -/
theorem nonempty_externalTensorCover (M : (pullback f f).Modules) (hM : M.IsCoherent) :
    Nonempty (ExternalTensorCover f M) := by
  have := hM
  obtain ⟨E, G, hE, hG, q, hq⟩ := exists_externalTensorProduct_epi R f f M
  exact ⟨⟨E, G, hE, hG, q, hq⟩⟩

end AlgebraicGeometry
