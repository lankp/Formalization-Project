/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModuleImageData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom

/-!
# Linear maps of sections over a morphism of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.chartDiagramPullback`: the inverse image of regular functions along the
  morphism of a diagram of charts.
* `AlgebraicGeometry.Space.ModuleFMap`: an `f`-linear map from the `𝒪_Y`-module `G` to the
  `𝒪_X`-module `F`: linear maps `G(V) → F(U)` for the diagrams of charts, compatible with
  restriction.

## Main results

* `AlgebraicGeometry.Space.ModuleFMap.ext`: two `f`-linear maps with the same values are equal.

## References

* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The inverse image of regular functions along the morphism of a diagram of charts. -/
noncomputable def chartDiagramPullback (f : X ⟶ Y)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj.obj (op d.V) ⟶
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O)).obj.obj (op d.U) :=
  (forget₂ CommRingCat.{u} RingCat.{u}).map
    (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map d.g).op)

/-- An `f`-linear map from the `𝒪_Y`-module `G` to the `𝒪_X`-module `F`: linear maps `G(V) → F(U)`
for the diagrams of charts, compatible with restriction. -/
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

/-- Two `f`-linear maps with the same values are equal. -/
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
