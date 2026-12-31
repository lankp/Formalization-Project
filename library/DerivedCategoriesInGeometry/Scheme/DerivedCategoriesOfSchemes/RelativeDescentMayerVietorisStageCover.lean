/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentMayerVietorisStageCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfect

/-!
# The cover of a union of two opens of the fixed stage

Let `U₀` and `V₀` be opens of the fixed stage `X₀` of a relative descent situation
[Stacks, Tag 0DI6].  They cut out two opens of the scheme `U₀ ∪ V₀`, which cover it.

## Main definitions

* `AlgebraicGeometry.RelativeDescentSituation.restrictSupOpenLeft`,
  `AlgebraicGeometry.RelativeDescentSituation.restrictSupOpenRight`: the opens of `U₀ ∪ V₀` cut out
  by `U₀` and by `V₀`.

## Main results

* `AlgebraicGeometry.RelativeDescentSituation.restrictSupOpenLeft_sup_restrictSupOpenRight`: the two
  opens cover `U₀ ∪ V₀`.

## References

* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.RelativeDescentSituation

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{u, u} I)

variable (U₀ V₀ : D.X₀.left.Opens)

/-- The open of `U₀ ∪ V₀` cut out by `U₀`. -/
abbrev restrictSupOpenLeft : (U₀ ⊔ V₀ : D.X₀.left.Opens).toScheme.Opens :=
  (U₀ ⊔ V₀ : D.X₀.left.Opens).ι ⁻¹ᵁ U₀

/-- The open of `U₀ ∪ V₀` cut out by `V₀`. -/
abbrev restrictSupOpenRight : (U₀ ⊔ V₀ : D.X₀.left.Opens).toScheme.Opens :=
  (U₀ ⊔ V₀ : D.X₀.left.Opens).ι ⁻¹ᵁ V₀

/-- **The two opens cut out by `U₀` and by `V₀` cover `U₀ ∪ V₀`.** -/
theorem restrictSupOpenLeft_sup_restrictSupOpenRight :
    D.restrictSupOpenLeft U₀ V₀ ⊔ D.restrictSupOpenRight U₀ V₀ = ⊤ :=
  (U₀ ⊔ V₀ : D.X₀.left.Opens).ι_preimage_self

end AlgebraicGeometry.RelativeDescentSituation

end
