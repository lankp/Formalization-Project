/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/GroupoidInSpaces/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.RelationsOverSpace
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Preliminaries.Categories.GroupoidInFunctors.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Groupoids in algebraic spaces: definitions (Stacks 043W, 043X)

The definition of a groupoid in algebraic spaces over an algebraic space `B` (**Stacks 043W**),
its morphisms with their identity and composition, the underlying groupoid in presheaves, and the
pre-relation cut out by its target and source, which is a pre-equivalence relation
(**Stacks 043X**).

## Main definitions

* `AlgebraicGeometry.composableToPullback`
* `AlgebraicGeometry.GroupoidInAlgebraicSpaces`: **Stacks 043W**, part (1).
* `AlgebraicGeometry.GroupoidInAlgebraicSpaces.Hom`: **Stacks 043W**, part (2).
* `AlgebraicGeometry.Space.groupoidPreRelation`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- The canonical map from the presheaf of composable pairs of arrows to the presheaf pullback of
the source and target morphisms. -/
noncomputable def composableToPullback {C : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : C.Contains S} {U R : (BigFppfOver C S hS)ᵒᵖ ⥤ Type u} (s t : R ⟶ U) :
    Deformation.composableArrows U R s t ⟶ pullback s t :=
  pullback.lift
    { app := fun _ => ↾ fun p => p.1.1
      naturality := by intros; rfl }
    { app := fun _ => ↾ fun p => p.1.2
      naturality := by intros; rfl }
    (by ext T p; exact p.2)

/-- **Stacks 043W, part (1).** A groupoid in algebraic spaces over an algebraic space `B` over
`S`: algebraic spaces of objects and of arrows, both over `B`, with source, target and
composition over `B`, whose evaluation at every test scheme is a groupoid. -/
@[stacks 043W "part (1): groupoid in algebraic spaces"]
structure GroupoidInAlgebraicSpaces
    (C : BigFppfSite.{u}) (S : Scheme.{u}) (hS : C.Contains S)
    (B : AlgebraicSpaces C S hS) where
  /-- The algebraic space of objects. -/
  objects : AlgebraicSpaces C S hS
  /-- The algebraic space of arrows. -/
  arrows : AlgebraicSpaces C S hS
  /-- The object space is over the base. -/
  objectsToBase : objects ⟶ B
  /-- The arrow space is over the base. -/
  arrowsToBase : arrows ⟶ B
  /-- The source map. -/
  source : arrows ⟶ objects
  /-- The target map. -/
  target : arrows ⟶ objects
  /-- The source map is a morphism over the base. -/
  source_over : source ≫ objectsToBase = arrowsToBase
  /-- The target map is a morphism over the base. -/
  target_over : target ≫ objectsToBase = arrowsToBase
  /-- Composition on the algebraic-space fibre product. -/
  comp : AlgebraicSpaces.fiberProduct C S hS source target ⟶ arrows
  /-- Composition is a morphism over the base, computed along the first projection. -/
  comp_over : comp ≫ arrowsToBase =
    (ObjectProperty.homMk (pullback.fst source.hom target.hom) :
      AlgebraicSpaces.fiberProduct C S hS source target ⟶ arrows) ≫ arrowsToBase
  /-- At every test scheme these maps form a groupoid. -/
  pointwiseGroupoid : ∀ T, Nonempty (Deformation.PointwiseGroupoid
    (source.hom.app T) (target.hom.app T)
    (fun p => (composableToPullback source.hom target.hom ≫ comp.hom).app T p))

namespace GroupoidInAlgebraicSpaces

/-- The underlying groupoid in presheaves of a groupoid in algebraic spaces: the same data, with
the algebraicity of the objects and the morphisms over the base forgotten. -/
@[stacks 044P "the groupoid data on the fppf site"]
noncomputable def toGroupoidInFunctors {C : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : C.Contains S} {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B) :
    Deformation.GroupoidInFunctors ((BigFppfOver C S hS)ᵒᵖ) where
  objects := G.objects.obj
  arrows := G.arrows.obj
  source := G.source.hom
  target := G.target.hom
  comp := composableToPullback G.source.hom G.target.hom ≫ G.comp.hom
  pointwiseGroupoid := G.pointwiseGroupoid

/-- **Stacks 043W, part (2).** A morphism of groupoids in algebraic spaces over the same base: a
morphism of the underlying groupoids in presheaves whose maps on objects and on arrows are
morphisms over the base. -/
@[stacks 043W "part (2): morphism of groupoids in algebraic spaces"]
structure Hom {C : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : C.Contains S} {B : AlgebraicSpaces C S hS}
    (G H : GroupoidInAlgebraicSpaces C S hS B) where
  /-- The underlying morphism of groupoids in presheaves. -/
  toGroupoidHom : Deformation.GroupoidInFunctors.Hom
    G.toGroupoidInFunctors H.toGroupoidInFunctors
  /-- The map on objects is a morphism over the base. -/
  mapObjects_over : toGroupoidHom.mapObjects ≫ H.objectsToBase.hom = G.objectsToBase.hom
  /-- The map on arrows is a morphism over the base. -/
  mapArrows_over : toGroupoidHom.mapArrows ≫ H.arrowsToBase.hom = G.arrowsToBase.hom

end GroupoidInAlgebraicSpaces

namespace Space

variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
  {B : AlgebraicSpaces C S hS}

/-- The pre-relation on the object space of a groupoid in algebraic spaces over `B`: the
morphism `(t, s)` to the fibre product of the object space with itself over `B`, taken in the
slice of presheaves over the underlying presheaf of `B`. -/
noncomputable abbrev groupoidPreRelation (G : GroupoidInAlgebraicSpaces C S hS B) :
    PreRelation (Over.mk G.arrowsToBase.hom) (Over.mk G.objectsToBase.hom) :=
  prod.lift
    (Over.homMk G.target.hom (congrArg (fun f : G.arrows ⟶ B => f.hom) G.target_over))
    (Over.homMk G.source.hom (congrArg (fun f : G.arrows ⟶ B => f.hom) G.source_over))

end Space

end AlgebraicGeometry

end
