/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeCechComplex/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Morphisms from affine schemes

## Main results

* `isAffineHom_of_isAffine_source`: a morphism from an affine scheme to a scheme with affine
  diagonal is affine.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01SG, 0BDX
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.RelativeCechComplex

variable {X : Scheme.{u}}

/-! ### Products of open subschemes -/

variable {α : Type} [Finite α] (V : α → Over X) [∀ a, IsOpenImmersion (V a).hom]

/-! ### Morphisms from affine schemes -/

/-- A morphism from an affine scheme to a scheme with affine diagonal is affine. -/
theorem isAffineHom_of_isAffine_source {W S : Scheme.{u}} [IsAffine W] (g : W ⟶ S)
    [IsAffineHom (pullback.diagonal (terminal.from S))] : IsAffineHom g := by
  have hri : MorphismProperty.RespectsIso (@IsAffineHom) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hdg : MorphismProperty.IsStableUnderBaseChange
      (MorphismProperty.diagonal @IsAffineHom) :=
    MorphismProperty.IsStableUnderBaseChange.diagonal
  have hpost : MorphismProperty.HasOfPostcompProperty (@IsAffineHom)
      (MorphismProperty.diagonal @IsAffineHom) :=
    MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr le_rfl
  refine MorphismProperty.of_postcomp (W := @IsAffineHom)
    (W' := MorphismProperty.diagonal @IsAffineHom) g (terminal.from S) ‹_› ?_
  have h : g ≫ terminal.from S = terminal.from W := terminal.hom_ext _ _
  rw [h]
  infer_instance

end DCAG.AlgebraicGeometry.RelativeCechComplex
