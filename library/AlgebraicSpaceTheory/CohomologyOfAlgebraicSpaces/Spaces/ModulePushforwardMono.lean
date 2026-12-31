/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentIntersectionPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback

/-!
# The direct image of a monomorphism of modules

## Main results

* `mono_modulePushforward_map`: the direct image along a morphism of algebraic spaces preserves
  monomorphisms of modules.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 03LU
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The direct image of a monomorphism of modules along a morphism of algebraic spaces is a
monomorphism. -/
theorem mono_modulePushforward_map (f : Y ⟶ X) {G G' : Modules.{u, u} B S hS Y.1 Y.2}
    (φ : G ⟶ G') (hφ : Mono φ) : Mono ((modulePushforward B S hS f).map φ) :=
  have := hφ
  have : (modulePushforward B S hS f).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_adjunction (modulePullbackAdjunction B S hS f)
  inferInstance

end AlgebraicGeometry.Space

end
