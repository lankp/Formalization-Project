/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/CurveFamilies.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import SchemeTheory.Descent.Germs.FiberDimension

/-!
# The category of families of curves (Stacks 0D4Z)

A *family of curves* is a morphism `f : X ⟶ S` whose base `S` is a scheme, whose total space
`X` is an algebraic space, and which is flat, proper, of finite presentation and of relative
dimension at most one. A morphism of families is a pair consisting of a morphism of total
spaces and a morphism of base schemes forming a cartesian square, and forgetting a family to
its base scheme exhibits the resulting category as a category over the big fppf site of
schemes.

The fibres of a family of curves are allowed to be reducible and non-reduced, so that the
category parametrizes proper schemes of dimension at most one; and the total space has to be
allowed to be an algebraic space rather than a scheme, since there are families of curves over
the affine line whose total space is not a scheme.

## Main definitions

* `AlgebraicGeometry.CurveFamily.instCategory`: the category of families of curves.

## Implementation notes

The big fppf site of the source is absolute, while this library's big fppf site is a
size-bounded category of schemes over a chosen base scheme. The two are reconciled by taking
the base to be `AlgebraicGeometry.integerBase`, the spectrum of the integers: it is a terminal
scheme (`AlgebraicGeometry.specULiftZIsTerminal`), so a scheme over it is a scheme with no
further data, and the slice site is the absolute one. Algebraic spaces over that base are the
full subcategory `AlgebraicGeometry.AlgebraicSpaces` of Stacks 02X2, and a base scheme is read
as an algebraic space by `AlgebraicGeometry.schemeSpace` of Stacks 04U8.

The relative dimension condition is Stacks 06LR, part (1), *relative dimension at most `d`* for
a morphism of algebraic spaces, at `d = 1`, written out: Stacks 06LR bounds the Stacks 04NM
relative dimension at each point of the source, which is the every-étale-chart condition
`AlgebraicGeometry.Space.HoldsOnEveryEtaleChartAtPoint` of Stacks 04NC applied to the
fibre-dimension property `AlgebraicGeometry.HasFiberDimensionAt` of Stacks 04NL. It is not
`AlgebraicGeometry.RelativeDimensionLE`, the scheme-level relative dimension of Stacks 02NJ.

Properness is `AlgebraicGeometry.Space.IsProper` of Stacks 03ZM, whose universal closedness is
stated over the topology on points of an algebraic space; by
`AlgebraicGeometry.Space.PointTopologyFamily.topology_eq` this is the topology of any family of
topologies satisfying Stacks 03BX.

Both constituents of a morphism of families are morphisms of the ambient categories and the
cartesian condition is a `CategoryTheory.IsPullback` in the category of algebraic spaces, so
identities and composition are componentwise and the two square laws are the identity and
pasting lemmas for pullback squares.

## References

* [Stacks Project, Tag 0D4Z](https://stacks.math.columbia.edu/tag/0D4Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- The spectrum of the integers, `Spec (ULift ℤ)`. -/
abbrev integerBase : Scheme.{u} := Spec (.of (ULift.{u} ℤ))

variable (B : BigFppfSite.{u}) (hZ : B.Contains integerBase)

/-- Reading a scheme of the big fppf site as an algebraic space takes a composite of morphisms
of schemes to the composite of the induced morphisms of algebraic spaces. -/
theorem schemeSpaceMap_comp {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {U V W : BigFppfOver B S hS} (f : U ⟶ V) (g : V ⟶ W) :
    schemeSpaceMap (f ≫ g) = schemeSpaceMap f ≫ schemeSpaceMap g := by
  simp [schemeSpaceMap]
  rfl

end AlgebraicGeometry

end
