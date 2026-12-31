/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/CompactificationSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Contains
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective

/-!
# Projective schemes in the big fppf site

## Main results

* `AlgebraicGeometry.Space.contains_of_isProjectiveMorphism`: a scheme that is H-projective over a
  scheme of the site is in the site.

## References

* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A scheme that is H-projective over a scheme of the site is in the site. -/
theorem contains_of_isProjectiveMorphism {D : BigFppfOver B S hS} {Y : Scheme.{u}}
    (p : Y ⟶ (BigFppfOver.toScheme B S hS).obj D) (hp : IsProjectiveMorphism p) :
    B.Contains Y :=
  have := isProper_of_isProjectiveMorphism p hp
  contains_of_locallyOfFiniteType_of_quasiCompact B S hS p

end AlgebraicGeometry.Space

end
