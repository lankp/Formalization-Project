/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentAdicPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentAbelian
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AnnihilatedByIdealPower
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# The pullback of modules on algebraic spaces preserves colimits

The pullback `f^*` of `𝒪`-modules along a morphism `f` of algebraic spaces is a left adjoint
(Stacks 03LU), so it preserves colimits and zero morphisms.

## Main results

* `AlgebraicGeometry.Space.preservesColimits_modulePullback`,
  `AlgebraicGeometry.Space.preservesFiniteColimits_modulePullback` and
  `AlgebraicGeometry.Space.preservesZeroMorphisms_modulePullback`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X X' : AlgebraicSpaces B S hS} (f : X' ⟶ X)

/-- Pullback of `𝒪`-modules along a morphism of algebraic spaces preserves colimits. -/
theorem preservesColimits_modulePullback :
    PreservesColimitsOfSize.{u, u + 1} (modulePullback B S hS f) :=
  (modulePullbackAdjunction B S hS f).leftAdjoint_preservesColimits

/-- Pullback of `𝒪`-modules along a morphism of algebraic spaces preserves finite colimits. -/
theorem preservesFiniteColimits_modulePullback :
    PreservesFiniteColimits (modulePullback B S hS f) :=
  have := preservesColimits_modulePullback B S hS f
  PreservesColimitsOfSize.preservesFiniteColimits _

/-- Pullback of `𝒪`-modules along a morphism of algebraic spaces preserves zero morphisms. -/
theorem preservesZeroMorphisms_modulePullback :
    (modulePullback B S hS f).PreservesZeroMorphisms :=
  have : (modulePullback B S hS f).IsLeftAdjoint :=
    ⟨_, ⟨modulePullbackAdjunction B S hS f⟩⟩
  inferInstance

end AlgebraicGeometry.Space
