/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitMorphismAt/ImageSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.FiniteTypeSystem
public import SchemeTheory.MorphismsOfSchemes.LimitMorphismAt.Dominant

/-!
# The inverse system of scheme-theoretic images of a good diagram

A good diagram for `X ⟶ S = lim S_i` over a stage `i` gives, for every later stage `i'`, a morphism
from `X` to the base change `S_{i'} ×_{S_i} W` of its model. The scheme-theoretic images of these
morphisms form an inverse system under `X`.

## Main definitions

* `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.stageTarget`: the base change `S_{i'}
  ×_{S_i} W`.

## Main results

* `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.imageSystem_map_imageι`,
  `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.imageCone_π_app_imageι`: the transition
  morphisms and the cone, followed by the inclusions of the images. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
  {D : LimitNoetherianSituation.{v, u} I} {X : Scheme.{u}} {f : X ⟶ D.limitScheme}
  (G : GoodDiagram D f)

/-- The base change `S_{i'} ×_{S_i} W` of the model of a good diagram to a later stage. -/
noncomputable abbrev stageTarget (j : Over (op G.index)) : Scheme.{u} :=
  pullback (D.system.map j.hom) G.modelMap

/-- A transition morphism of the images followed by the inclusion of the image is the inclusion
followed by the transition morphism of the base changes. -/
@[simp]
lemma imageSystem_map_imageι {j k : Over (op G.index)} (a : j ⟶ k) :
    G.imageSystem.map a ≫ (G.stageMap k).imageι =
      (G.stageMap j).imageι ≫ G.stageTargetMap a :=
  G.imageTransition_imageι a

/-- The morphism from `X` to an image followed by the inclusion of the image is the morphism from
`X` to the base change. -/
@[simp]
lemma imageCone_π_app_imageι (j : Over (op G.index)) :
    G.imageCone.π.app j ≫ (G.stageMap j).imageι = G.stageMap j :=
  Scheme.Hom.toImage_imageι _

end AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram
