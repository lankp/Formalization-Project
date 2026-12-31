/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/IndQuasiAffine/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.IndQuasiAffine.Comp
public import SchemeTheory.MoreOnMorphisms.IndQuasiAffine.QuasiAffineAndImmersion
public import SchemeTheory.MoreOnMorphisms.Morphisms.Affine.QuasiAffineQuasiFinite

/-!
# Base change of ind-quasi-affine morphisms

## Main results

* `AlgebraicGeometry.isIndQuasiAffineHom_isStableUnderBaseChange`: ind-quasi-affine morphisms are
  stable under base change.

## References

* [Stacks Project, Tag 0AP7](https://stacks.math.columbia.edu/tag/0AP7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Ind-quasi-affine morphisms are stable under base change. -/
@[stacks 0AP7]
instance isIndQuasiAffineHom_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (@IsIndQuasiAffineHom : MorphismProperty Scheme.{u}) := by
  have hri : (AffineTargetMorphismProperty.of
      (@IsIndQuasiAffineHom : MorphismProperty Scheme.{u})).toProperty.RespectsIso :=
    AffineTargetMorphismProperty.respectsIso_of _
  have := HasAffineProperty.of_isZariskiLocalAtTarget
    (@IsIndQuasiAffineHom : MorphismProperty Scheme.{u})
  refine HasAffineProperty.isStableUnderBaseChange
    (AffineTargetMorphismProperty.IsStableUnderBaseChange.mk _ ?_)
  intro X Y S _ _ f g hg
  have hgP : IsIndQuasiAffineHom g := hg
  have : IsAffineHom (pullback.snd f g) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback f g)
      inferInstance
  have : IsQuasiAffineHom (pullback.snd f g) := isQuasiAffineHom_of_isAffineHom _
  have : IsIndQuasiAffineHom (pullback.fst f g ≫ f) := by
    rw [pullback.condition]
    exact MorphismProperty.comp_mem _ _ _ inferInstance hgP
  exact isIndQuasiAffineHom_of_comp (pullback.fst f g) f

end AlgebraicGeometry
