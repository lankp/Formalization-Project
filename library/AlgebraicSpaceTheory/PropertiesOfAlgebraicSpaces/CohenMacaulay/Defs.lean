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
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Preliminaries.Tags.Attribute

/-!
# Cohen–Macaulay algebraic spaces: definition

A locally Noetherian algebraic space $X$ is Cohen–Macaulay at a point $x$ if the depth of its local
ring at $x$ is the dimension of this ring.  The dimension is AxiomMath's
`AlgebraicGeometry.Space.localRingDimension` (Stacks, Tag 04NA), and the depth follows its
construction: the infimum of the depths on the étale charts above the point, which all agree if the
space is locally Noetherian.

## Main definitions

* `AlgebraicGeometry.Space.localRingDepth`: the depth of the local ring of an algebraic space at a
  point.
* `DCAG.AlgebraicSpace.IsCohenMacaulayAt`: an algebraic space is Cohen–Macaulay at a point.
* `DCAG.AlgebraicSpace.IsCohenMacaulay`: an algebraic space is Cohen–Macaulay.

## Implementation notes

AxiomMath's `AlgebraicGeometry.Space.IsCohenMacaulayAt` (Stacks, Tag 0E0V) is a property of a
morphism at a point of its source, and not of an algebraic space.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Definitions 3.4 and 6.1.
* [Stacks] The Stacks Project, Tags 00LI and 04NA.

## Tags

algebraic space, Cohen–Macaulay, depth, Krull dimension
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Space

open CategoryTheory IsLocalRing

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Definition 3.4** (`def:local-depth-dimension`), the depth.  The depth of the local ring of an
algebraic space at a point: the infimum of the depths of the local rings of the étale charts at the
points above it.  On a locally Noetherian algebraic space all these depths agree
(`AlgebraicGeometry.Space.localRingDepth_eq_of_chartPoint`).

Source statement: With notation as in
Lemma 3.3, the depth and the Krull dimension of the local ring of $X$ at $x$ are respectively the
integers $\operatorname{depth}(\mathcal{O}_{U,u})$ and $\dim(\mathcal{O}_{U,u})$.  These are
respectively denoted by $\operatorname{depth}_x(X)$ and $\dim_x^{\mathrm{loc}}(X)$.

The dimension is AxiomMath's `AlgebraicGeometry.Space.localRingDimension` (Stacks 04NA). -/
@[paper Lan26k "def:local-depth-dimension" "(depth)"]
noncomputable def localRingDepth (x : points B S hS F) : ℕ∞ :=
  sInf {d | ∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ F)
    (u : (BigFppfOver.toScheme B S hS).obj U),
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a ∧
    ChartPoint B S hS U a u x ∧
    Module.depth (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) (maximalIdeal _)
      (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) = d}

attribute [paper Lan26k "def:local-depth-dimension" "(dimension)"] localRingDimension

end AlgebraicGeometry.Space

open AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Definition 6.1** (`def:cohen_macaulay`), at a point.

Source statement: "Let $X$ be a locally Noetherian algebraic space. We say that $X$ is
Cohen–Macaulay at $x \in |X|$ if
$\operatorname{depth}_x(X) = \dim_x^{\mathrm{loc}}(X)$." -/
@[paper Lan26k "def:cohen_macaulay" "(at a point)"]
def IsCohenMacaulayAt (X : AlgebraicSpaces B S hS) (x : points B S hS X.1) : Prop :=
  AlgebraicGeometry.Space.localRingDepth B S hS x = localRingDimension B S hS x

/-- **Definition 6.1** (`def:cohen_macaulay`), at every point.

Source statement: "Let $X$ be a locally Noetherian algebraic space. [...] If this holds at every
point of $|X|$, we say $X$ is Cohen–Macaulay." -/
@[paper Lan26k "def:cohen_macaulay" "(at every point)"]
def IsCohenMacaulay (X : AlgebraicSpaces B S hS) : Prop :=
  ∀ x : points B S hS X.1, IsCohenMacaulayAt X x

end DCAG.AlgebraicSpace
