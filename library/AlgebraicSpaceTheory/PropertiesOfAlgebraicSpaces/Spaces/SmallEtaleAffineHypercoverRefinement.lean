/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleAffineHypercoverRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource
public import SchemeTheory.Descent.Morphisms.EtaleSourceLocality
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
import Preliminaries.Tags.StacksAttribute

/-!
# The affine étale charts of an algebraic space

The set of étale charts of an algebraic space whose underlying scheme is affine. A covering of an
affine scheme by étale morphisms has a finite refinement by affine schemes, so every covering of a
member of this set has a finite refinement with members in the set.

## Main definitions

* `AlgebraicGeometry.Space.SmallEtale.affineObjects`: the set of affine étale charts.

## References

* [Stacks Project, Tag 0218](https://stacks.math.columbia.edu/tag/0218)
* [Stacks Project, Tag 0GMS](https://stacks.math.columbia.edu/tag/0GMS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-! ### Refinements of étale coverings of affine schemes -/

add_to_stacks 0218 exists_finite_affine_etale_refinement

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The set of étale charts of $F$ whose underlying scheme is affine. -/
def SmallEtale.affineObjects : Set (SmallEtale B S hS F) :=
  {W | IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W)}

end Space

end AlgebraicGeometry

end
