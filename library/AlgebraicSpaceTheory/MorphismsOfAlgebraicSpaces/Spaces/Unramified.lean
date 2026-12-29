/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Unramified.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.SetTheory.Monomorphism
public import Preliminaries.SetTheory.Pullback
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import SchemeTheory.GroupoidSchemes.Spaces.EquivalenceRelations
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SiteLocalSurjectivity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage

/-!
# Unramified and universally injective morphisms of algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S`, that is a morphism of
presheaves on the big fppf site of `S`. Following [Stacks Project, Tag 03ZH], `f` is
*unramified*, respectively *G-unramified*, when the scheme morphism underlying every commuting
square of étale scheme charts of it is unramified, respectively G-unramified; and it has either
property *at* a point of its source when it has that property on some open subspace of the
source containing the point. This file also records universal injectivity of `f`.

Unramifiedness, universal injectivity and formal unramifiedness are exactly the ingredients of
the characterization of a morphism which is both unramified and a monomorphism,
[Stacks Project, Tag 05W6]: there, `f` is unramified and a monomorphism if and only if it is
unramified and universally injective, if and only if it is locally of finite type and a
monomorphism, if and only if it is universally injective, locally of finite type and formally
unramified.

## Main definitions

* `AlgebraicGeometry.Space.IsUnramified`: **Stacks 03ZH**, part (1).
* `AlgebraicGeometry.Space.UniversallyInjective` — defined in
  `StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/UniversallyInjective.lean`, not here —
  is universal injectivity of `f`: every base change of `f` along a morphism from an algebraic
  space induces an injective map on points.

## Implementation notes

Parts (1) and (3) of Tag 03ZH are the every-chart condition of Tag 03MJ,
`AlgebraicGeometry.Space.HoldsOnEveryEtaleChart`, applied to the scheme-morphism classes
`AlgebraicGeometry.Unramified` and `AlgebraicGeometry.GUnramified` of Tag 02G4, parts (3) and
(4) — exactly as the sister notion `AlgebraicGeometry.Space.IsSmooth` (Tag 03ZC) is the same
condition at `AlgebraicGeometry.Smooth`; this is condition (1) of Tag 03MJ, which is what
Tag 03ZH takes as the definition. Parts (2) and (4) follow the shape of
`AlgebraicGeometry.Space.IsSmoothAt`: an open subfunctor of the source, in the sense of
Tag 02YU, together with a point of it lying over the given point, and the restriction of the
morphism along the inclusion.

Note that `AlgebraicGeometry.Unramified` here is the scheme-morphism class of Tag 02G4 and
*not* a property of morphisms of algebraic spaces; inside the namespace
`AlgebraicGeometry.Space` it is written `_root_.AlgebraicGeometry.Unramified` to make that
unambiguous, and likewise for `AlgebraicGeometry.GUnramified`.

Namesake warning: `Algebra.IsUnramifiedAt` is the commutative-algebra notion about a prime of a
ring and is unrelated to `AlgebraicGeometry.Space.IsUnramifiedAt`.

Universal injectivity quantifies over algebraic spaces `Y'` over the same base and *all*
morphisms `Y' ⟶ Y`, and the fibre product `Y' ×_Y X` is the categorical pullback of presheaves,
which exists because the target category is `Type u`. The map on points is
`AlgebraicGeometry.Space.pointsMap` of Tag 03BU. Algebraicity of `X` and `Y` is not assumed:
as with the other predicates of this layer, it is imposed by clients.

`AlgebraicGeometry.Space.FormallyUnramified` is not defined here: it stands next to its siblings
`AlgebraicGeometry.Space.FormallySmooth` and `AlgebraicGeometry.Space.FormallyEtale` in
`StacksFrontier/AlgebraicGeometry/Spaces/FormallySmooth/Defs.lean`, so that the three notions of
Tag 049S are stated against literally the same test diagram —
`AlgebraicGeometry.Space.IsSquareZeroClosedImmersion` and `AlgebraicGeometry.Space.IsLift` — and
the composition and base-change statements can be made uniformly in them.

Every definition is an abbreviation, as in the rest of the algebraic-space layer, so that the
chart, pullback and lifting APIs stay exposed without conversion lemmas.

## References

* [Stacks Project, Tag 02G4](https://stacks.math.columbia.edu/tag/02G4)
* [Stacks Project, Tag 03MV](https://stacks.math.columbia.edu/tag/03MV)
* [Stacks Project, Tag 03ZH](https://stacks.math.columbia.edu/tag/03ZH)
* [Stacks Project, Tag 049S](https://stacks.math.columbia.edu/tag/049S)
* [Stacks Project, Tag 05VZ](https://stacks.math.columbia.edu/tag/05VZ)
* [Stacks Project, Tag 05W6](https://stacks.math.columbia.edu/tag/05W6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Chart

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Unramified morphisms -/

/-- **Stacks 03ZH, part (1).** A morphism of algebraic spaces over `S` is *unramified* when the
scheme morphism in every commuting square of étale scheme charts is unramified. -/
@[stacks 03ZH "part (1): unramified morphisms"]
abbrev IsUnramified (f : X ⟶ Y) : Prop :=
  HoldsOnEveryEtaleChart B S hS
    (@_root_.AlgebraicGeometry.Unramified : MorphismProperty Scheme.{u}) f

end Chart

end AlgebraicGeometry.Space

end
