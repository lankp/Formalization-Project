/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/DiagonalResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Perfect.DiagonalResolution
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.ExternalTensorResolution

/-!
# The diagonal of a scheme with the resolution property is resolved by external tensor products

Let `R` be a Noetherian ring and let `X` be a separated scheme of finite type over `R` having the
resolution property. Write `Δ : X ⟶ X ×_R X` for the diagonal and `𝒪_Δ = Δ_*𝒪_X`. Then there is
an exact sequence

`… → ℰ₂ ⊠ 𝒢₂ → ℰ₁ ⊠ 𝒢₁ → ℰ₀ ⊠ 𝒢₀ → 𝒪_Δ → 0`

of `𝒪_{X ×_R X}`-modules in which every `ℰᵢ` and every `𝒢ᵢ` is a finite locally free
`𝒪_X`-module and `ℰ ⊠ 𝒢 = pr₁^*ℰ ⊗ pr₂^*𝒢` is the external tensor product.

`X` being separated over `R`, the diagonal is a closed immersion, so `𝒪_Δ` is a coherent
`𝒪_{X ×_R X}`-module. A coherent module on `X ×_R X` is a quotient of an external tensor product
of finite locally free modules; the kernel of such a quotient map is again coherent, because
`X ×_R X` is Noetherian and both the kernel's ambient module and its quotient are coherent, so
the same statement applies to it and the construction can be repeated indefinitely.

## Main results

* `AlgebraicGeometry.nonempty_externalTensorCover`: a coherent module on `X ×_R X` admits a
  surjection from an external tensor product of finite locally free modules on `X`.

## References

* [Stacks Project, Tag 0FZ2](https://stacks.math.columbia.edu/tag/0FZ2)
* [Stacks Project, Tag 0FZ0](https://stacks.math.columbia.edu/tag/0FZ0)
* [Stacks Project, Tag 087T](https://stacks.math.columbia.edu/tag/087T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (R : Type u) [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f] [QuasiCompact f] [HasResolutionProperty X]

/-- **A coherent module on `X ×_R X` is covered by an external tensor product of finite locally
free modules.** This is [Stacks, Tag 0FZ0] for the two factors of `X ×_R X`, packaged as the
covering datum from which a resolution of the diagonal is assembled. -/
theorem nonempty_externalTensorCover (M : (pullback f f).Modules) (hM : M.IsCoherent) :
    Nonempty (ExternalTensorCover f M) := by
  have := hM
  obtain ⟨E, G, hE, hG, q, hq⟩ := exists_externalTensorProduct_epi R f f M
  exact ⟨⟨E, G, hE, hG, q, hq⟩⟩

end AlgebraicGeometry

end
