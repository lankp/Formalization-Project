/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/FunctorialComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Normalization.RelativeSmoothBaseChange

/-!
# Functoriality of the relative normalization

* `AlgebraicGeometry.Scheme.Hom.normalizationMap_comp`: the morphism of relative normalizations of a
  composite of commutative squares is the composite of the morphisms.

## References

* [Stacks Project, Tag 035J](https://stacks.math.columbia.edu/tag/035J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {Y₁ Y₂ Y₃ X₁ X₂ X₃ : Scheme.{u}}

/-- The morphism of relative normalizations of a composite of commutative squares is the composite
of the morphisms. -/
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
