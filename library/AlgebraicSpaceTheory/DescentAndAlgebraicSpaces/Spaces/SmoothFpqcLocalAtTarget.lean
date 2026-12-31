/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmoothFpqcLocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcTargetLocalityTransfer
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothTfae
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcLocalAtTarget
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.CategoryTheory.Sites.PreservesLimits
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductDecomposition
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteCoproduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothMorphismProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.SheafCoproduct
public import Preliminaries.Categories.Limits.VanKampenCoproducts
public import Preliminaries.SitesAndSheaves.FiniteLimits
public import Preliminaries.SitesAndSheaves.UliftYonedaCoproduct
public import SchemeTheory.Descent.SmoothFpqcLocalAtTarget

/-!
# Smooth morphisms of algebraic spaces are fpqc local on the base

## Main results

* `AlgebraicGeometry.Space.smooth_isLocalAtTarget_fpqc`: being smooth is fpqc local on the base.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Space

/-- **Stacks 0429.** Being smooth is local on the base for the fpqc topology on the algebraic
spaces over `S`. -/
@[stacks 0429]
instance smooth_isLocalAtTarget_fpqc (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) :
    (smoothMorphismProperty B S hS).IsLocalAtTarget
      (Topology.precoverage.{u, v} .fpqc B S hS) :=
  holdsOnEveryEtaleChart_isLocalAtTarget_fpqc B S hS (@Smooth.{u})
    Smooth.isEtaleLocalOnSourceAndTarget

end AlgebraicGeometry.Space

end
