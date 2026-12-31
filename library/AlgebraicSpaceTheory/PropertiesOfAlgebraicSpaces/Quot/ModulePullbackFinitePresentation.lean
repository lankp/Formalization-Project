/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/CoherentStackPullbackStability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Mathlib.LinearAlgebra.Matrix.Rank
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSite

/-!
# The pullback of modules of finite presentation on algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isFinitePresentationOnSite_modulePullback`: the pullback of a module of
  finite presentation along a morphism of algebraic spaces is of finite presentation.

## References

* [Stacks, Tags 03DO and 05VR]
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X' X : AlgebraicSpaces B S hS}

/-- The pullback of a module of finite presentation along a morphism of algebraic spaces is of
finite presentation ([Stacks, Tag 03DO]). -/
@[stacks 05VR "consequences (1) and (2), finite presentation"]
theorem isFinitePresentationOnSite_modulePullback (g : X' ⟶ X)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : SheafOfModules.IsFinitePresentationOnSite F) :
    SheafOfModules.IsFinitePresentationOnSite ((modulePullback B S hS g).obj F) :=
  DCAG.Sheaves.FinitePresentation.pullbackModules_isFinitePresentationOnSite
    (smallEtaleRingedToposModulesHom B S hS g) F hF

end AlgebraicGeometry.Space
