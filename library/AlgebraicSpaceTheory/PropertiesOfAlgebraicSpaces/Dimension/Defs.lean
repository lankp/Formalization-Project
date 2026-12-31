/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import Preliminaries.Tags.Attribute

/-!
# Equidimensional algebraic spaces: definition

An algebraic space $X$ is equidimensional if its dimension at every point is the dimension of $X$.
The dimension $\dim_x(X)$ at a point and the dimension $\dim X$ are AxiomMath's
`AlgebraicGeometry.Space.dimensionAtPoint` (Stacks, Tag 04N5) and
`AlgebraicGeometry.Space.dimension` (Stacks, Tag 04N6).

## Main definitions

* `DCAG.AlgebraicSpace.IsEquidimensional`: equidimensional algebraic spaces.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Definition 2.2.
* [Stacks] The Stacks Project, Tags 04N5 and 04N6.

## Tags

algebraic space, Krull dimension, equidimensional
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Definition 2.2** (`def:equidimensional`): equidimensional algebraic spaces.

Source statement: "Let $X$ be an algebraic space locally of finite type over a field $k$. We say
that $X$ is equidimensional if $\dim_x(X) = \dim X$ for every $x \in |X|$."

The condition is stated for every algebraic space. -/
@[paper Lan26k "def:equidimensional"]
def IsEquidimensional (X : AlgebraicSpaces B S hS) : Prop :=
  ∀ x : points B S hS X.1, dimensionAtPoint B S hS X.1 X.2 x = dimension B S hS X.1 X.2

end DCAG.AlgebraicSpace
