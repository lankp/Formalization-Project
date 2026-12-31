/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/IndQuasiAffine/QuasiAffineAndImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.IndQuasiAffine
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffine

/-!
# Quasi-affine morphisms and immersions are ind-quasi-affine

## Main results

* `AlgebraicGeometry.isIndQuasiAffineHom_of_isQuasiAffineHom`: quasi-affine morphisms are
  ind-quasi-affine.
* `AlgebraicGeometry.isIndQuasiAffineHom_of_isImmersion`: immersions are ind-quasi-affine.

## References

* [Stacks Project, Tag 0F1W](https://stacks.math.columbia.edu/tag/0F1W)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A quasi-affine morphism of schemes is ind-quasi-affine. -/
@[stacks 0F1W "quasi-affine morphisms"]
instance isIndQuasiAffineHom_of_isQuasiAffineHom {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsQuasiAffineHom f] : IsIndQuasiAffineHom f := by
  refine ⟨fun U hU ↦ ⟨fun W hW ↦ ?_⟩⟩
  have : (f ⁻¹ᵁ U).toScheme.IsQuasiAffine := IsQuasiAffineHom.isQuasiAffine_preimage U hU
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp hW
  exact Scheme.IsQuasiAffine.of_isImmersion W.ι

/-- An immersion of schemes is ind-quasi-affine. -/
@[stacks 0F1W "immersions"]
instance isIndQuasiAffineHom_of_isImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsImmersion f] : IsIndQuasiAffineHom f := by
  refine ⟨fun U hU ↦ ⟨fun W hW ↦ ?_⟩⟩
  have : IsAffine U.toScheme := hU
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp hW
  exact Scheme.IsQuasiAffine.of_isImmersion (W.ι ≫ f ∣_ U)

end AlgebraicGeometry
