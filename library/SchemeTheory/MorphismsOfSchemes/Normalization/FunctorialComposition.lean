/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/FunctorialComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Normalization.RelativeSmoothBaseChange

/-!
# The relative normalization is a functor on commutative squares

For a commutative square of quasi-compact quasi-separated morphisms of schemes,
`AlgebraicGeometry.Scheme.Hom.normalizationMap` is the canonical morphism of their relative
normalizations. The canonical morphism of two squares stacked vertically is the composite of the
canonical morphisms of the two squares.

## Main results

* `AlgebraicGeometry.Scheme.Hom.normalizationMap_comp`: the canonical morphism of a vertical
  composite of squares is the composite of the canonical morphisms.

## References

* [Stacks Project, Tag 035J](https://stacks.math.columbia.edu/tag/035J)
* [Stacks Project, Tag 035E](https://stacks.math.columbia.edu/tag/035E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {Y₁ Y₂ Y₃ X₁ X₂ X₃ : Scheme.{u}}

/-- **Functoriality of the canonical morphism of relative normalizations.** Two commutative
squares stacked vertically compose to a commutative square, and the canonical morphism of the
composite square is the composite of the canonical morphisms. -/
theorem normalizationMap_comp (f₁ : Y₁ ⟶ X₁) (f₂ : Y₂ ⟶ X₂) (f₃ : Y₃ ⟶ X₃)
    [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]
    [QuasiCompact f₃] [QuasiSeparated f₃]
    (gY : Y₂ ⟶ Y₁) (gX : X₂ ⟶ X₁) (sq : gY ≫ f₁ = f₂ ≫ gX)
    (hY : Y₃ ⟶ Y₂) (hX : X₃ ⟶ X₂) (sq' : hY ≫ f₂ = f₃ ≫ hX) :
    normalizationMap f₂ f₃ hY hX sq' ≫ normalizationMap f₁ f₂ gY gX sq =
      normalizationMap f₁ f₃ (hY ≫ gY) (hX ≫ gX)
        (by rw [Category.assoc, sq, ← Category.assoc, sq', Category.assoc]) :=
  normalizationMap_unique f₁ f₃ (hY ≫ gY) (hX ≫ gX) _ _
    (by rw [← Category.assoc, toNormalization_normalizationMap, Category.assoc,
      toNormalization_normalizationMap, Category.assoc])
    (by rw [Category.assoc, normalizationMap_fromNormalization, ← Category.assoc,
      normalizationMap_fromNormalization, Category.assoc])

end AlgebraicGeometry.Scheme.Hom

end
