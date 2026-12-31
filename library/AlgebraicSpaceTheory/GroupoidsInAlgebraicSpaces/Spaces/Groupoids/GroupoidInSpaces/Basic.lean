/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/GroupoidInSpaces/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.RelationsOverSpace
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Categories.GroupoidInFunctors.Basic
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite

/-!
# Groupoids in algebraic spaces

The groupoids in algebraic spaces over an algebraic space `B` ([Stacks, Tag 043W]) and the
pre-relation of target and source ([Stacks, Tag 043X]).

## Main definitions

* `AlgebraicGeometry.GroupoidInAlgebraicSpaces`, with the morphisms
  `AlgebraicGeometry.GroupoidInAlgebraicSpaces.Hom`.
* `AlgebraicGeometry.GroupoidInAlgebraicSpaces.toGroupoidInFunctors`: the groupoid in presheaves.
* `AlgebraicGeometry.Space.groupoidPreRelation`: the pre-relation `(t, s)`.
* `AlgebraicGeometry.composableToPullback`: the map from the pairs of composable arrows to the fibre
  product of source and target.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 043W, 043X, 044P
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- The map from the pairs of composable arrows to the fibre product of source and target. -/
noncomputable def composableToPullback {C : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : C.Contains S} {U R : (BigFppfOver C S hS)ᵒᵖ ⥤ Type u} (s t : R ⟶ U) :
    Deformation.composableArrows U R s t ⟶ pullback s t :=
  pullback.lift { app _ := ↾fun p ↦ p.1.1 } { app _ := ↾fun p ↦ p.1.2 } (by ext T p; exact p.2)

/-- The first projection of the image of a composable pair in the fibre product. -/
theorem composableToPullback_app_fst {C : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : C.Contains S} {U R : (BigFppfOver C S hS)ᵒᵖ ⥤ Type u} (s t : R ⟶ U)
    (T : (BigFppfOver C S hS)ᵒᵖ) (p : (Deformation.composableArrows U R s t).obj T) :
    (pullback.fst s t).app T ((composableToPullback s t).app T p) = p.1.1 := by
  have h : composableToPullback s t ≫ pullback.fst s t = _ := pullback.lift_fst _ _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h T) p

/-- The second projection of the image of a composable pair in the fibre product. -/
theorem composableToPullback_app_snd {C : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : C.Contains S} {U R : (BigFppfOver C S hS)ᵒᵖ ⥤ Type u} (s t : R ⟶ U)
    (T : (BigFppfOver C S hS)ᵒᵖ) (p : (Deformation.composableArrows U R s t).obj T) :
    (pullback.snd s t).app T ((composableToPullback s t).app T p) = p.1.2 := by
  have h : composableToPullback s t ≫ pullback.snd s t = _ := pullback.lift_snd _ _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h T) p

/-- **Stacks 043W, part (1).** A groupoid in algebraic spaces over an algebraic space `B`: algebraic
spaces `U` of objects and `R` of arrows over `B`, with source, target and composition over `B`, that
give a groupoid on the sections over every scheme of the site. -/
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
  /-- Composition is a morphism over the base. -/
  comp_over : comp ≫ arrowsToBase =
    (ObjectProperty.homMk (pullback.fst source.hom target.hom) :
      AlgebraicSpaces.fiberProduct C S hS source target ⟶ arrows) ≫ arrowsToBase
  /-- At every test scheme these maps form a groupoid. -/
  pointwiseGroupoid : ∀ T, Nonempty (Deformation.PointwiseGroupoid
    (source.hom.app T) (target.hom.app T)
    (fun p ↦ (composableToPullback source.hom target.hom ≫ comp.hom).app T p))

namespace GroupoidInAlgebraicSpaces

/-- The groupoid in presheaves of a groupoid in algebraic spaces. -/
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

/-- **Stacks 043W, part (2).** A morphism of groupoids in algebraic spaces over `B`: a morphism of
groupoids in presheaves whose maps on objects and on arrows are morphisms over `B`. -/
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

/-- The pre-relation `(t, s) : R ⟶ U ×_B U` of a groupoid in algebraic spaces over `B`, in the
category of presheaves over `B`. -/
noncomputable abbrev groupoidPreRelation (G : GroupoidInAlgebraicSpaces C S hS B) :
    PreRelation (Over.mk G.arrowsToBase.hom) (Over.mk G.objectsToBase.hom) :=
  prod.lift
    (Over.homMk G.target.hom (congrArg (fun f : G.arrows ⟶ B ↦ f.hom) G.target_over))
    (Over.homMk G.source.hom (congrArg (fun f : G.arrows ⟶ B ↦ f.hom) G.source_over))

/-- The target map of the pre-relation of a groupoid is that of the groupoid. -/
theorem groupoidPreRelation_target_left (G : GroupoidInAlgebraicSpaces C S hS B) :
    (groupoidPreRelation G).target.left = G.target.hom := by
  simp [groupoidPreRelation]

/-- The source map of the pre-relation of a groupoid is that of the groupoid. -/
theorem groupoidPreRelation_source_left (G : GroupoidInAlgebraicSpaces C S hS B) :
    (groupoidPreRelation G).source.left = G.source.hom := by
  simp [groupoidPreRelation]

end Space

end AlgebraicGeometry

end
