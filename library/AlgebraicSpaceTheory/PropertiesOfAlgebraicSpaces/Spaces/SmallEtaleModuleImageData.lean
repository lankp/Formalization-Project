/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModuleImageData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic

/-!
# The chartwise universal property of the direct image of modules

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` contained in a big fppf
site `B`. Attached to `f` is the adjoint pair

`f^* : Mod(𝒪_Y) ⟶ Mod(𝒪_X)`, `f_* : Mod(𝒪_X) ⟶ Mod(𝒪_Y)`

on the modules of the small étale sites. This file defines a linear map of sections along `f`,
the universal property that characterizes the direct image among functors admitting such maps,
and the structure bundling the direct and inverse images of modules with their properties.

## Main definitions

* `AlgebraicGeometry.Space.ModuleFMap`: a linear map of sections along a morphism of algebraic
  spaces: a map of sections for every commutative diagram of étale scheme charts, natural under
  simultaneous restriction of both charts, additive, and semilinear over pullback of regular
  functions along the vertical scheme morphism.

## Main results

* `AlgebraicGeometry.Space.ModuleFMap.ext`: a linear map along `f` is determined by its values
  on sections.

## Implementation notes

The first two fields of `AlgebraicGeometry.Space.ModuleFMap` are those of
`AlgebraicGeometry.Space.FMap`, for the presheaves of sets underlying the two modules. They are
written out rather than inherited because `FMap` is stated for presheaves of types on the small
étale sites while a module is a presheaf of modules over the structure sheaf. The two further
fields are additivity and semilinearity over `AlgebraicGeometry.Space.chartDiagramPullback`,
pullback of regular functions along the vertical scheme morphism of the chart diagram.

`AlgebraicGeometry.Space.ModulePushforwardPresentation` is a structure and not a `Prop`: the
correspondence between module morphisms and linear maps is data, and the direct image is
determined by it only up to the canonical isomorphism
`AlgebraicGeometry.Space.ModulePushforwardPresentation.objIso`. Its `naturality` field, which
says the counit is natural in the source module, fixes the functor on morphisms as well as on
objects.

The module universe is the universe `u` of the structure rings. The sections of the direct
image over an étale chart `V` of `Y` are a limit over the étale charts of `X` above `X ×_Y V`,
an index category that is only essentially small at `u`, and `Type m` for `m` unrelated to `u`
is not closed under `u`-sized limits.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03G9](https://stacks.math.columbia.edu/tag/03G9)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- Pullback of regular functions along the vertical scheme morphism of a diagram of étale
scheme charts, as a homomorphism of the sheaves of rings in which the modules are indexed. -/
noncomputable def chartDiagramPullback (f : X ⟶ Y)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj.obj (op d.V) ⟶
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O)).obj.obj (op d.U) :=
  (forget₂ CommRingCat.{u} RingCat.{u}).map
    (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map d.g).op)

/-- A linear map of sections along a morphism `f : X ⟶ Y` of algebraic spaces, evaluated on
every commutative diagram of étale scheme charts.  The coefficient map is pullback of regular
functions along the vertical scheme morphism of the diagram. -/
structure ModuleFMap (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (G : Modules.{u, u} B S hS Y.1 Y.2) where
  /-- The map of sections attached to a chart diagram. -/
  app : (d : ChartDiagram B S hS X.1 Y.1 f.hom) →
    G.val.obj (op d.V) → F.val.obj (op d.U)
  /-- The maps of sections are compatible with étale restriction of both charts. -/
  naturality : ∀ (d d' : ChartDiagram B S hS X.1 Y.1 f.hom)
      (i : d'.U ⟶ d.U) (j : d'.V ⟶ d.V),
      (SmallEtale.toOver B S hS X.1).map i ≫ d.g =
        d'.g ≫ (SmallEtale.toOver B S hS Y.1).map j →
      ∀ s : G.val.obj (op d.V),
        app d' (G.val.map j.op s) = F.val.map i.op (app d s)
  /-- The maps of sections are additive. -/
  map_add (d : ChartDiagram B S hS X.1 Y.1 f.hom) (s t : G.val.obj (op d.V)) :
    app d (s + t) = app d s + app d t
  /-- The maps of sections are semilinear over pullback of regular functions along the vertical
  scheme morphism. -/
  map_smul (d : ChartDiagram B S hS X.1 Y.1 f.hom)
      (r : ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj.obj (op d.V))
      (s : G.val.obj (op d.V)) :
    app d (r • s) = chartDiagramPullback B S hS f d r • app d s

/-- A linear map along `f` is determined by its values on sections. -/
@[ext]
theorem ModuleFMap.ext {f : X ⟶ Y} {F : Modules.{u, u} B S hS X.1 X.2}
    {G : Modules.{u, u} B S hS Y.1 Y.2}
    {a b : ModuleFMap B S hS f F G} (h : a.app = b.app) : a = b := by
  cases a
  cases b
  cases h
  rfl

end AlgebraicGeometry.Space

end
