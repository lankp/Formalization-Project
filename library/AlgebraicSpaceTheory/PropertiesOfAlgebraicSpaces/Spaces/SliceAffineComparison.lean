/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SliceAffineComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleDenseSubsite

/-!
# The affine étale charts are cover dense

Every étale chart of an algebraic space has a covering by affine étale charts.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.isCoverDense_affineEtaleInclusion`: the affine étale charts
  are cover dense in the small étale site.

## References

* [Stacks Project, Tag 04JS](https://stacks.math.columbia.edu/tag/04JS)
-/

@[expose] public section

open CategoryTheory Opposite

universe m u

namespace AlgebraicGeometry.Space.SmallEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (X : SmallEtale B S hS F)

include hF in
/-- The affine étale charts are cover dense in the small étale site of an algebraic space. -/
theorem isCoverDense_affineEtaleInclusion :
    (AffineEtale.inclusion B S hS F).IsCoverDense (topology B S hS F) :=
  (AffineEtale.inclusion_isSpecialCocontinuous B S hS F hF).2.isCoverDense'

end AlgebraicGeometry.Space.SmallEtale

end
