/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/BottomRankStratum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The existence of the derived pullbacks, as a property

## Main definitions

* `AlgebraicGeometry.Space.BottomRankStratum.HasDerivedModulePullbacks`: the left derived functor of
  the pullback of modules exists for every morphism of algebraic spaces.

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space.BottomRankStratum

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The left derived functor `Lf^*` of the pullback of modules exists for every morphism `f` of
algebraic spaces over `S`. -/
def HasDerivedModulePullbacks : Prop :=
  ∀ {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y),
    (smallEtaleModulePullbackOnHomotopy B S hS f).HasLeftDerivedFunctor
      (smallEtaleModuleQuasiIso B S hS Y)

end AlgebraicGeometry.Space.BottomRankStratum
