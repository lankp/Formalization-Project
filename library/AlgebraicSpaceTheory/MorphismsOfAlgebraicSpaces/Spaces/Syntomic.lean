/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Syntomic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs

/-!
# Syntomic morphisms of algebraic spaces

Being syntomic — flat and locally of finite presentation with local complete intersection
fibres — is étale local on the source and target, stable under base change and fppf local on
the target, so by Tag 03MJ it transfers to morphisms of algebraic spaces: a morphism of
algebraic spaces over `S` is *syntomic* when the scheme morphism it induces in every
commuting square of étale charts is syntomic. It is *syntomic at a point* of its source when
it is syntomic on some open subspace containing that point.

## Main definitions

* `AlgebraicGeometry.Space.IsSyntomic`: **Stacks 03Z7**, part (1).

## Main results

There are no propositional results. Both definitions are abbreviations, so the chart API of
`AlgebraicGeometry.Space.HoldsOnEveryEtaleChart` applies to them directly.

## Implementation notes

The every-chart condition `AlgebraicGeometry.Space.HoldsOnEveryEtaleChart` is condition (1)
of Tag 03MJ; its equivalence with the some-chart condition is the content of that tag and is
not available, so the every-chart form is the definition, exactly as in the source. The
scheme-level predicate tested on charts is `AlgebraicGeometry.Syntomic` of Tag 01UC.

Part (2) quantifies over open subspaces of the source in the sense of Tag 02YU, and records
the point as the image of a point of that subspace; the source of a morphism of algebraic
spaces need not be a scheme, so this is the form the source's reduction to charts takes.

## References

* [Stacks Project, Tag 03Z7](https://stacks.math.columbia.edu/tag/03Z7)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03Z7, part (1).** A morphism of algebraic spaces over `S` is *syntomic* when
the scheme morphism underlying every commuting square of étale scheme charts of it is
syntomic. -/
@[stacks 03Z7 "part (1): syntomic morphisms"]
abbrev IsSyntomic (f : X ⟶ Y) : Prop :=
  HoldsOnEveryEtaleChart B S hS
    (@AlgebraicGeometry.Syntomic.{u} : MorphismProperty Scheme.{u}) f

end AlgebraicGeometry.Space

end
