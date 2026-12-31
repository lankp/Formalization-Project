/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SchemeTheoreticImage/Variety.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Reduced
public import SchemeTheory.Varieties.Defs.Basic

/-!
# The scheme-theoretic image of an integral scheme

A quasi-compact morphism is dominant onto its scheme-theoretic image.  Hence the image of an
irreducible scheme is irreducible, and the image of an integral scheme is integral.

## Main results

* `AlgebraicGeometry.Scheme.Hom.irreducibleSpace_image`: the image of an irreducible scheme is
  irreducible.
* `AlgebraicGeometry.Scheme.Hom.isIntegral_image`: the image of an integral scheme is integral.

## References

* [Stacks Project, Tag 056B](https://stacks.math.columbia.edu/tag/056B)
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- The scheme-theoretic image of an irreducible scheme under a quasi-compact morphism is
irreducible. -/
@[ega "I 9.5.9" "(ii), irreducible case"]
instance irreducibleSpace_image (f : X ⟶ Y) [IrreducibleSpace X] [QuasiCompact f] :
    IrreducibleSpace f.image := by
  have h := ((IrreducibleSpace.isIrreducible_univ X).image _
    f.toImage.continuous.continuousOn).closure
  rw [Set.image_univ, f.toImage.denseRange.closure_range] at h
  exact (irreducibleSpace_def _).2 h

/-- The scheme-theoretic image of an integral scheme under a quasi-compact morphism is integral. -/
@[ega "I 9.5.9" "(ii), integral case"]
instance isIntegral_image (f : X ⟶ Y) [IsIntegral X] [QuasiCompact f] : IsIntegral f.image :=
  isIntegral_of_irreducibleSpace_of_isReduced _

end AlgebraicGeometry.Scheme.Hom

end
