/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Deformations/DerivedExistenceHypotheses.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperPermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubset

/-!
# Closed subsets of proper algebraic spaces

Let `f : X ⟶ Y` be a proper morphism of algebraic spaces.  Every closed subset of the points of `X`
is proper over `Y`.

## Main results

* `AlgebraicGeometry.Space.isProperOver_of_isProper`: the statement above.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 04XY, 04XZ, 0CZD
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `f : X ⟶ Y` be a proper morphism of algebraic spaces.  Every closed subset of the points of
`X` is proper over `Y`. -/
theorem isProperOver_of_isProper (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (hproper : IsProper B S hS f) (T : Set (points B S hS X)) (hT : _root_.IsClosed T) :
    IsProperOver B S hS hX hY f hf T hT :=
  isProper_comp' B S hS (reducedClosedSubspace B S hS X hX T hT).ι f hX hY
    (isProper_ι_reducedClosedSubspace B S hS X hX T hT) hproper

end AlgebraicGeometry.Space

end
