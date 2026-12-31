/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SeparatedAffineBase
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator

/-!
# Affine algebraic spaces are separated

## Main results

* `AlgebraicGeometry.Space.isAbsolutelySeparated_of_isAffineSpace`: an affine algebraic space is
  separated.

## References

* [Stacks Project, Tag 03BS](https://stacks.math.columbia.edu/tag/03BS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An affine algebraic space is separated. -/
theorem isAbsolutelySeparated_of_isAffineSpace {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAffineSpace B S hS F) : IsAbsolutelySeparated B S hS F := by
  obtain ⟨T, hT, ⟨e⟩⟩ := hF
  exact isAbsolutelySeparated_of_isSeparated_to_affine B S hS T hT e.hom
    (isSeparated_of_isIso B S hS e.hom)

end AlgebraicGeometry.Space
