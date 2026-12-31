/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NormalizationInConstruction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.QuasiFiniteNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NormalizationQuasiFiniteLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiGluingCover
public import SchemeTheory.MorphismsOfSchemes.Normalization.FunctorialComposition
public import SchemeTheory.MorphismsOfSchemes.Normalization.RelativeSmoothBaseChange
public import SchemeTheory.MorphismsOfSchemes.Normalization.Size

/-!
# The relative normalization is in the site

## Main results

* `AlgebraicGeometry.Space.contains_normalization`: a big fppf site contains the relative
  normalization of every quasi-compact, quasi-separated morphism of its objects.

## References

* [Stacks Project, Tag 0ABP](https://stacks.math.columbia.edu/tag/0ABP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A big fppf site contains the relative normalization of every quasi-compact, quasi-separated
morphism of its objects. -/
theorem contains_normalization (X₀ Y₀ : BigFppfOver B S hS) (f₀ : X₀ ⟶ Y₀)
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map f₀)]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map f₀)] :
    B.Contains ((BigFppfOver.toScheme B S hS).map f₀).normalization :=
  (Scheme.Hom.size_normalization_le ((BigFppfOver.toScheme B S hS).map f₀)).trans_lt
    (max_lt X₀.left.property Y₀.left.property)

end AlgebraicGeometry.Space

end
