/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Gorenstein/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Gorenstein.FibreLocalRing
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat.AtAPoint
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.ProductOfDomains
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinTransport
public import Preliminaries.MoreOnAlgebra.Etale.PermanenceOfProperties
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Basic

/-!
# Gorenstein morphisms of algebraic spaces: the definition

## Main definitions

* `IsGorensteinAt`: morphisms that are Gorenstein at a point of the source.
* `IsGorenstein`: Gorenstein morphisms.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0E14
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/-- A morphism of algebraic spaces over `S` is *Gorenstein at* a point `x` of its source if it is
flat at `x` and, in every étale chart at `x`, the local ring of the fibre is Noetherian and
Gorenstein. -/
@[stacks 0E14 "part (1): at a point"]
abbrev IsGorensteinAt (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (x : points B S hS X) : Prop :=
  IsFlatAt B S hS f x ∧
    HoldsOnEveryEtaleChartAtPoint B S hS (@HasGorensteinFiberLocalRing.{u}) f x

/-- A morphism of algebraic spaces over `S` is *Gorenstein* if it is Gorenstein at every point of
its source. -/
@[stacks 0E14 "part (2): morphism"]
abbrev IsGorenstein (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) : Prop :=
  ∀ x : points B S hS X, IsGorensteinAt B S hS f x

end AlgebraicGeometry.Space
