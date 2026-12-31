/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Proper/LocallyProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.LocallyProjectiveHProjective.Sym
public import SchemeTheory.MorphismsOfSchemes.Projective.BaseChange

/-!
# Locally projective morphisms are proper

## Main results

* `AlgebraicGeometry.isProper_of_isLocallyProjective`: a locally projective morphism is proper.
* `AlgebraicGeometry.IsProjective.isProper`: a projective morphism is proper.

## References

* [Stacks Project, Tag 01WC](https://stacks.math.columbia.edu/tag/01WC)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- A locally projective morphism is proper ([Stacks, Tag 01WC]). -/
@[stacks 01WC]
theorem isProper_of_isLocallyProjective (hf : IsLocallyProjective f) : IsProper f :=
  isProper_of_isLocallyProjectiveMorphism f
    (DCAG.LocallyProjectiveHProjective.isLocallyProjective_iff_isLocallyProjectiveMorphism.mp hf)

/-- A projective morphism is proper. -/
theorem IsProjective.isProper (hf : IsProjective f) : IsProper f :=
  isProper_of_isLocallyProjective hf.isLocallyProjective

end AlgebraicGeometry
