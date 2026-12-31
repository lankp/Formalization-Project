/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CohomologyAffineCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Global sections of abelian sheaves on the small étale site

## Main results

* `AlgebraicGeometry.Space.smallEtaleGamma_additive`: the functor of global sections of abelian
  sheaves on the small étale site is additive, so that it has right derived functors.

## References

* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The functor of global sections of abelian sheaves on the small étale site is additive. -/
instance smallEtaleGamma_additive :
    (Sheaf.Γ (SmallEtale.topology B S hS F) Ab.{u + 1}).Additive :=
  Functor.additive_of_preserves_binary_products _

end AlgebraicGeometry.Space

end
