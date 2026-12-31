/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeNormalizationAlgebraCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageAlgebraOverHomEquiv
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageSectionsGlobalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleDenseSubsite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralClosureSheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralUniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralAffine

/-!
# The direct image algebra of an integral morphism

## Main results

* `AlgebraicGeometry.Space.isIntegral_pushforwardAlgebra_of_isIntegralHom`: the direct image of the
  structure sheaf along an integral morphism is an integral algebra.

## References

* [Stacks Project, Tag 0A0Q](https://stacks.math.columbia.edu/tag/0A0Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The direct image of the structure sheaf along an integral morphism is an integral algebra. -/
theorem isIntegral_pushforwardAlgebra_of_isIntegralHom {X Y : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : IsIntegralHom B S hS f.hom) :
    (pushforwardAlgebra B S hS (Over.mk f)).IsIntegral :=
  isIntegral_pushforwardAlgebra_of_universallyClosed B S hS f
    ((isIntegralHom_iff_isAffineHom_and_universallyClosed B S hS Y.property X.property
      f.hom).1 hf).2

end AlgebraicGeometry.Space

end
