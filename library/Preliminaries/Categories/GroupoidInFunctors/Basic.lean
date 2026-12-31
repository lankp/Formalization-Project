/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Deformation/Groupoid/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.Grothendieck
import Preliminaries.Tags.StacksAttribute

/-!
# Groupoids in functors

A groupoid in functors on a category `C` consists of functors `U, R : C ⥤ Type` with a source, a
target and a composition that make `U(T)` and `R(T)` a groupoid for every object `T` of `C`.

## Main definitions

* `Deformation.GroupoidInFunctors`: the groupoids in functors on `C`, with their morphisms
  `Deformation.GroupoidInFunctors.Hom`, a category.
* `Deformation.GroupoidInFunctors.Evaluation`: the groupoid at an object of `C`.
* `Deformation.GroupoidInFunctors.Hom.evaluation`: the functor between these groupoids that a
  morphism defines.
* `Deformation.GroupoidInFunctors.identity`, `Deformation.inverseArrow`: the identity of an object
  and the inverse of an arrow.

## Main results

* `Deformation.existsUnique_identity`, `Deformation.existsUnique_inverse`: identities and inverses
  are natural transformations.

## References

* [Stacks Project, Tag 06K3](https://stacks.math.columbia.edu/tag/06K3)
* [Stacks Project, Tag 06K5](https://stacks.math.columbia.edu/tag/06K5)
* [Stacks Project, Tag 06KB](https://stacks.math.columbia.edu/tag/06KB)
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace Deformation

/-- A groupoid with objects `U` and arrows `R`, whose source, target and composition are the given
ones. The composition `g ≫ f` is `comp (f, g)`. -/
structure PointwiseGroupoid {U R : Type w} (source target : R → U)
    (comp : { p : R × R // source p.1 = target p.2 } → R) where
  /-- A groupoid structure on the set of objects. -/
  groupoid : Groupoid.{w} U
  /-- The morphisms from `x` to `y` are the arrows with source `x` and target `y`. -/
  arrowEquiv : ∀ x y,
    (@Quiver.Hom U groupoid.toCategory.toQuiver x y) ≃
      { a : R // source a = x ∧ target a = y }
  /-- The composition of morphisms is `comp`. -/
  comp_eq : ∀ {x y z : U}
    (g : @Quiver.Hom U groupoid.toCategory.toQuiver x y)
    (f : @Quiver.Hom U groupoid.toCategory.toQuiver y z),
    (arrowEquiv x z (@CategoryStruct.comp U groupoid.toCategory.toCategoryStruct x y z g f)).1 =
      comp ⟨((arrowEquiv y z f).1, (arrowEquiv x y g).1),
        (arrowEquiv y z f).2.1.trans (arrowEquiv x y g).2.2.symm⟩

namespace PointwiseGroupoid

variable {U R : Type w} {source target : R → U}
  {comp : { p : R × R // source p.1 = target p.2 } → R}

/-- For arrows `a` and `b` with `source a = target b`, the composition of the morphisms of `b` and
`a` is `comp (a, b)`. -/
theorem comp_eq_arrowEquiv_comp (H : PointwiseGroupoid source target comp)
    (a b : R) (hab : source a = target b) :
    (H.arrowEquiv (source b) (target a)
        (@CategoryStruct.comp U H.groupoid.toCategory.toCategoryStruct
          (source b) (target b) (target a)
          ((H.arrowEquiv (source b) (target b)).symm ⟨b, rfl, rfl⟩)
          ((H.arrowEquiv (target b) (target a)).symm ⟨a, hab, rfl⟩))).1 =
      comp ⟨(a, b), hab⟩ := by
  simpa using H.comp_eq ((H.arrowEquiv (source b) (target b)).symm ⟨b, rfl, rfl⟩)
    ((H.arrowEquiv (target b) (target a)).symm ⟨a, hab, rfl⟩)

/-- The source of `comp (a, b)` is that of `b`. -/
theorem source_comp (H : PointwiseGroupoid source target comp)
    (a b : R) (hab : source a = target b) :
    source (comp ⟨(a, b), hab⟩) = source b := by
  rw [← H.comp_eq_arrowEquiv_comp a b hab]
  exact (H.arrowEquiv (source b) (target a) _).2.1

/-- The target of `comp (a, b)` is that of `a`. -/
theorem target_comp (H : PointwiseGroupoid source target comp)
    (a b : R) (hab : source a = target b) :
    target (comp ⟨(a, b), hab⟩) = target a := by
  rw [← H.comp_eq_arrowEquiv_comp a b hab]
  exact (H.arrowEquiv (source b) (target a) _).2.2

end PointwiseGroupoid

/-- The functor of pairs `(f, g)` of arrows such that the source of `f` is the target of `g`. -/
@[implicit_reducible]
def composableArrows {C : Type u} [Category.{v} C]
    (U R : Functor.{v, w} C (Type w)) (source target : R ⟶ U) :
    Functor.{v, w} C (Type w) where
  obj T := { p : R.obj T × R.obj T // source.app T p.1 = target.app T p.2 }
  map {X Y} f := ↾ fun p ↦ ⟨(R.map f p.1.1, R.map f p.1.2), by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, p.2]⟩
  map_id X := by ext p <;> simp
  map_comp f g := by ext p <;> simp

/-- A groupoid in functors on `C`: functors of objects and of arrows with natural transformations
source, target and composition that define a groupoid at every object of `C`. -/
@[stacks 06K3 "objects"]
structure GroupoidInFunctors (C : Type u) [Category.{v} C] where
  /-- The functor of objects. -/
  objects : Functor.{v, w} C (Type w)
  /-- The functor of arrows. -/
  arrows : Functor.{v, w} C (Type w)
  /-- The source natural transformation. -/
  source : arrows ⟶ objects
  /-- The target natural transformation. -/
  target : arrows ⟶ objects
  /-- Composition of composable arrows. -/
  comp : composableArrows objects arrows source target ⟶ arrows
  /-- The values at every object of `C` form a groupoid. -/
  pointwiseGroupoid : ∀ T, Nonempty (PointwiseGroupoid (source.app T) (target.app T)
    (fun p ↦ comp.app T p))

namespace GroupoidInFunctors

/-- A groupoid structure on the values of `G` at `T`. -/
noncomputable def pointwiseData {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors C) (T : C) :
    PointwiseGroupoid (G.source.app T) (G.target.app T) (fun p ↦ G.comp.app T p) :=
  Classical.choice (G.pointwiseGroupoid T)

/-- The objects of the groupoid at `T`. -/
@[implicit_reducible]
def Evaluation {C : Type u} [Category.{v} C] (G : GroupoidInFunctors C) (T : C) :=
  G.objects.obj T

/-- The groupoid at `T`. -/
noncomputable instance evaluationGroupoid {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors C) (T : C) : Groupoid.{w} (G.Evaluation T) :=
  (G.pointwiseData T).groupoid

/-- The morphisms from `x` to `y` in the groupoid at `T` are the arrows with source `x` and target
`y`. -/
noncomputable def evaluationArrowEquiv {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors C) (T : C) (x y : G.Evaluation T) :
    (x ⟶ y) ≃ { a : G.arrows.obj T // G.source.app T a = x ∧ G.target.app T a = y } :=
  (G.pointwiseData T).arrowEquiv x y

/-- The composition of arrows `a` and `b` such that the source of `a` is the target of `b`. -/
@[implicit_reducible]
def compose {C : Type u} [Category.{v} C] (G : GroupoidInFunctors C) (T : C)
    (a b : G.arrows.obj T) (h : G.source.app T a = G.target.app T b) : G.arrows.obj T :=
  G.comp.app T (show { p : G.arrows.obj T × G.arrows.obj T //
    G.source.app T p.1 = G.target.app T p.2 } from ⟨(a, b), h⟩)

/-- The arrow of the identity of `x` in the groupoid at `T`. -/
noncomputable def identity {C : Type u} [Category.{v} C] (G : GroupoidInFunctors C)
    (T : C) (x : G.Evaluation T) : G.arrows.obj T :=
  (G.evaluationArrowEquiv T x x (𝟙 x)).1

/-- The arrow of the identity of `x` is `GroupoidInFunctors.identity`. -/
@[simp]
theorem evaluationArrowEquiv_id {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors C) (T : C) (x : G.Evaluation T) :
    (G.evaluationArrowEquiv T x x (𝟙 x)).1 = G.identity T x := rfl

/-- The arrow of a composition of morphisms is the composition of their arrows. -/
@[simp]
theorem evaluationArrowEquiv_comp {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors C) (T : C) {x y z : G.Evaluation T}
    (g : x ⟶ y) (f : y ⟶ z) :
    (G.evaluationArrowEquiv T x z (g ≫ f)).1 =
      G.compose T (G.evaluationArrowEquiv T y z f).1
        (G.evaluationArrowEquiv T x y g).1
        ((G.evaluationArrowEquiv T y z f).2.1.trans
          (G.evaluationArrowEquiv T x y g).2.2.symm) :=
  (G.pointwiseData T).comp_eq g f

/-- A morphism of groupoids in functors. -/
@[ext, stacks 06K3 "morphisms"]
structure Hom {C : Type u} [Category.{v} C]
    (G H : GroupoidInFunctors C) where
  /-- The natural map on objects. -/
  mapObjects : G.objects ⟶ H.objects
  /-- The natural map on arrows. -/
  mapArrows : G.arrows ⟶ H.arrows
  /-- The maps respect the source. -/
  map_source : ∀ (T : C) (a : G.arrows.obj T),
    H.source.app T (mapArrows.app T a) = mapObjects.app T (G.source.app T a)
  /-- The maps respect the target. -/
  map_target : ∀ (T : C) (a : G.arrows.obj T),
    H.target.app T (mapArrows.app T a) = mapObjects.app T (G.target.app T a)
  /-- The maps respect identities. -/
  map_id : ∀ (T : C) (x : G.Evaluation T),
    mapArrows.app T (G.identity T x) = H.identity T (mapObjects.app T x)
  /-- The maps respect the composition. -/
  map_comp : ∀ (T : C) (a b : G.arrows.obj T)
      (h : G.source.app T a = G.target.app T b),
    H.compose T (mapArrows.app T a) (mapArrows.app T b)
        ((map_source T a).trans ((congrArg (mapObjects.app T) h).trans (map_target T b).symm)) =
      mapArrows.app T (G.compose T a b h)

/-- The functor between the groupoids at `T` that a morphism of groupoids in functors defines. -/
@[implicit_reducible]
noncomputable def Hom.evaluation {C : Type u} [Category.{v} C]
    {G H : GroupoidInFunctors C} (F : Hom G H) (T : C) : G.Evaluation T ⥤ H.Evaluation T where
  obj x := F.mapObjects.app T x
  map {x y} f := (H.evaluationArrowEquiv T _ _).symm
    ⟨F.mapArrows.app T (G.evaluationArrowEquiv T x y f).1,
      (F.map_source T _).trans (congrArg (F.mapObjects.app T) (G.evaluationArrowEquiv T x y f).2.1),
      (F.map_target T _).trans (congrArg (F.mapObjects.app T) (G.evaluationArrowEquiv T x y f).2.2)⟩
  map_id x := by
    apply (H.evaluationArrowEquiv T _ _).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    simp only [evaluationArrowEquiv_id]
    exact F.map_id T x
  map_comp f g := by
    apply (H.evaluationArrowEquiv T _ _).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    simp only [evaluationArrowEquiv_comp, Equiv.apply_symm_apply]
    exact (F.map_comp T _ _ _).symm

/-- `Hom.evaluation` on objects is the map on objects. -/
@[simp]
theorem Hom.evaluation_obj {C : Type u} [Category.{v} C]
    {G H : GroupoidInFunctors C} (F : Hom G H) (T : C) (x : G.Evaluation T) :
    (F.evaluation T).obj x = F.mapObjects.app T x := rfl

/-- `Hom.evaluation` on the arrow of a morphism is the map on arrows. -/
@[simp]
theorem Hom.evaluation_map_arrow {C : Type u} [Category.{v} C]
    {G H : GroupoidInFunctors C} (F : Hom G H) (T : C)
    {x y : G.Evaluation T} (f : x ⟶ y) :
    (H.evaluationArrowEquiv T _ _ ((F.evaluation T).map f)).1 =
      F.mapArrows.app T (G.evaluationArrowEquiv T x y f).1 :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

/-- The identity morphism of a groupoid in functors. -/
@[simps]
def Hom.id {C : Type u} [Category.{v} C] (G : GroupoidInFunctors C) : Hom G G where
  mapObjects := 𝟙 G.objects
  mapArrows := 𝟙 G.arrows
  map_source _ _ := rfl
  map_target _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl

/-- Composition of morphisms of groupoids in functors. -/
@[simps]
def Hom.comp {C : Type u} [Category.{v} C] {G H K : GroupoidInFunctors C}
    (f : Hom G H) (g : Hom H K) : Hom G K where
  mapObjects := f.mapObjects ≫ g.mapObjects
  mapArrows := f.mapArrows ≫ g.mapArrows
  map_source T a := by simp [f.map_source, g.map_source]
  map_target T a := by simp [f.map_target, g.map_target]
  map_id T x := by simp [f.map_id, g.map_id]
  map_comp T a b h := by
    have hf : H.source.app T (f.mapArrows.app T a) =
        H.target.app T (f.mapArrows.app T b) :=
      (f.map_source T a).trans ((congrArg (f.mapObjects.app T) h).trans (f.map_target T b).symm)
    have hg : K.source.app T (g.mapArrows.app T (f.mapArrows.app T a)) =
        K.target.app T (g.mapArrows.app T (f.mapArrows.app T b)) :=
      (g.map_source T (f.mapArrows.app T a)).trans
        ((congrArg (g.mapObjects.app T) hf).trans (g.map_target T (f.mapArrows.app T b)).symm)
    change K.compose T (g.mapArrows.app T (f.mapArrows.app T a))
        (g.mapArrows.app T (f.mapArrows.app T b)) hg =
        g.mapArrows.app T (f.mapArrows.app T (G.compose T a b h))
    rw [g.map_comp T _ _ hf, f.map_comp]

/-- The category of groupoids in functors on `C`. -/
instance {C : Type u} [Category.{v} C] : Category (GroupoidInFunctors C) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := by ext <;> simp
  comp_id f := by ext <;> simp
  assoc f g h := by ext <;> simp

end GroupoidInFunctors

variable {C : Type u} [Category.{v} C]

/-- The map from the morphisms `x ⟶ y` in the groupoid at `T` to the morphisms `f(x) ⟶ f(y)` in the
groupoid at `T'`, for `f : T ⟶ T'`. -/
private noncomputable def evalMap (G : GroupoidInFunctors.{u, v, w} C) {T T' : C} (f : T ⟶ T')
    {x y : G.Evaluation T} (g : x ⟶ y) :
    (show G.Evaluation T' from G.objects.map f x) ⟶ (show G.Evaluation T' from G.objects.map f y) :=
  (G.evaluationArrowEquiv T' _ _).symm ⟨G.arrows.map f (G.evaluationArrowEquiv T x y g).1,
    by simp [(G.evaluationArrowEquiv T x y g).2.1], by simp [(G.evaluationArrowEquiv T x y g).2.2]⟩

/-- `evalMap` respects compositions. -/
private theorem evalMap_comp (G : GroupoidInFunctors.{u, v, w} C) {T T' : C} (f : T ⟶ T')
    {x y z : G.Evaluation T} (g : x ⟶ y) (h : y ⟶ z) :
    evalMap G f (g ≫ h) = evalMap G f g ≫ evalMap G f h := by
  apply (G.evaluationArrowEquiv T' _ _).injective
  apply Subtype.ext
  let a := G.evaluationArrowEquiv T x y g
  let b := G.evaluationArrowEquiv T y z h
  let p : (composableArrows G.objects G.arrows G.source G.target).obj T :=
    ⟨(b.1, a.1), b.2.1.trans a.2.2.symm⟩
  simp only [evalMap, Equiv.apply_symm_apply, G.evaluationArrowEquiv_comp,
    GroupoidInFunctors.compose]
  exact (NatTrans.naturality_apply G.comp f p).symm

/-- The functor from the groupoid at `T` to that at `T'` of a morphism `T ⟶ T'`. -/
private noncomputable def evalFunctor (G : GroupoidInFunctors.{u, v, w} C) {T T' : C}
    (f : T ⟶ T') : G.Evaluation T ⥤ G.Evaluation T' where
  obj := G.objects.map f
  map := evalMap G f
  map_id x := (cancel_epi (evalMap G f (𝟙 x))).1
    ((evalMap_comp G f (𝟙 x) (𝟙 x)).symm.trans
      ((congrArg (evalMap G f) (Category.comp_id _)).trans (Category.comp_id _).symm))
  map_comp := evalMap_comp G f

/-- The arrow of the image of a morphism under `evalFunctor` is the image of its arrow. -/
private theorem evaluationArrowEquiv_evalFunctor_map (G : GroupoidInFunctors.{u, v, w} C)
    {T T' : C} (f : T ⟶ T') {x y : G.Evaluation T} (g : x ⟶ y) :
    (G.evaluationArrowEquiv T' _ _ ((evalFunctor G f).map g)).1 =
      G.arrows.map f (G.evaluationArrowEquiv T x y g).1 :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

/-- The map of arrows of a morphism `f` of `C` respects identities. -/
theorem GroupoidInFunctors.arrows_map_identity (G : GroupoidInFunctors.{u, v, w} C) {T T' : C}
    (f : T ⟶ T') (x : G.Evaluation T) :
    G.arrows.map f (G.identity T x) = G.identity T' (G.objects.map f x) :=
  (evaluationArrowEquiv_evalFunctor_map G f (𝟙 x)).symm.trans
    (congrArg (fun g ↦ (G.evaluationArrowEquiv T' _ _ g).1) ((evalFunctor G f).map_id x))

/-- The inverse of an arrow in the groupoid at `T`. -/
noncomputable def inverseArrow (G : GroupoidInFunctors.{u, v, w} C) (T : C)
    (a : G.arrows.obj T) : G.arrows.obj T :=
  (G.evaluationArrowEquiv T (G.target.app T a) (G.source.app T a)
    (Groupoid.inv ((G.evaluationArrowEquiv T (G.source.app T a)
      (G.target.app T a)).symm ⟨a, rfl, rfl⟩))).1

/-- The source of the inverse of an arrow is the target of the arrow. -/
theorem inverseArrow_source (G : GroupoidInFunctors.{u, v, w} C) (T : C)
    (a : G.arrows.obj T) : G.source.app T (inverseArrow G T a) = G.target.app T a :=
  (G.evaluationArrowEquiv T _ _ _).2.1

/-- The target of the inverse of an arrow is the source of the arrow. -/
theorem inverseArrow_target (G : GroupoidInFunctors.{u, v, w} C) (T : C)
    (a : G.arrows.obj T) : G.target.app T (inverseArrow G T a) = G.source.app T a :=
  (G.evaluationArrowEquiv T _ _ _).2.2

/-- The inverse of an arrow `a` with source `x` and target `y` is the arrow of the inverse of the
morphism `x ⟶ y` of `a`. -/
theorem inverseArrow_eq_of_endpoints (G : GroupoidInFunctors.{u, v, w} C) (T : C)
    (a : G.arrows.obj T) {x y : G.Evaluation T} (hs : G.source.app T a = x)
    (ht : G.target.app T a = y) :
    inverseArrow G T a =
      (G.evaluationArrowEquiv T y x
        (Groupoid.inv ((G.evaluationArrowEquiv T x y).symm ⟨a, hs, ht⟩))).1 := by
  subst x
  subst y
  rfl

/-- The map of arrows of a morphism `f` of `C` respects the composition. -/
theorem GroupoidInFunctors.arrows_map_compose (G : GroupoidInFunctors.{u, v, w} C) {T T' : C}
    (f : T ⟶ T') (a b : G.arrows.obj T) (h : G.source.app T a = G.target.app T b)
    (h' : G.source.app T' (G.arrows.map f a) = G.target.app T' (G.arrows.map f b)) :
    G.arrows.map f (G.compose T a b h) =
      G.compose T' (G.arrows.map f a) (G.arrows.map f b) h' :=
  (NatTrans.naturality_apply G.comp f
    (⟨(a, b), h⟩ : { p : G.arrows.obj T × G.arrows.obj T //
      G.source.app T p.1 = G.target.app T p.2 })).symm

/-- The map of arrows of a morphism `f` of `C` respects inverses. -/
theorem GroupoidInFunctors.arrows_map_inverseArrow (G : GroupoidInFunctors.{u, v, w} C) {T T' : C}
    (f : T ⟶ T') (a : G.arrows.obj T) :
    G.arrows.map f (inverseArrow G T a) = inverseArrow G T' (G.arrows.map f a) := by
  let b := (G.evaluationArrowEquiv T _ _).symm ⟨a, rfl, rfl⟩
  have hs : G.source.app T' (G.arrows.map f a) = G.objects.map f (G.source.app T a) :=
    NatTrans.naturality_apply G.source f a
  have ht : G.target.app T' (G.arrows.map f a) = G.objects.map f (G.target.app T a) :=
    NatTrans.naturality_apply G.target f a
  have ha : a = (G.evaluationArrowEquiv T _ _ b).1 :=
    (congrArg Subtype.val (Equiv.apply_symm_apply
      (G.evaluationArrowEquiv T (G.source.app T a) (G.target.app T a)) ⟨a, rfl, rfl⟩)).symm
  have hb : (G.evaluationArrowEquiv T' _ _).symm ⟨G.arrows.map f a, hs, ht⟩ =
      (evalFunctor G f).map b :=
    congrArg (G.evaluationArrowEquiv T' _ _).symm
      (Subtype.ext (congrArg (G.arrows.map f) ha))
  have hinv : (evalFunctor G f).map (Groupoid.inv b) = Groupoid.inv ((evalFunctor G f).map b) := by
    rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, Functor.map_inv]
  exact (evaluationArrowEquiv_evalFunctor_map G f (Groupoid.inv b)).symm.trans
    ((congrArg (fun g ↦ (G.evaluationArrowEquiv T' _ _ g).1)
      (hinv.trans (congrArg Groupoid.inv hb.symm))).trans
        (inverseArrow_eq_of_endpoints G T' _ hs ht).symm)

/-- There is exactly one natural transformation from objects to arrows that takes an object to its
identity. -/
@[stacks 06K5 "identity"]
theorem existsUnique_identity (G : GroupoidInFunctors.{u, v, w} C) :
    ∃! e : G.objects ⟶ G.arrows,
      ∀ (T : C) (x : G.Evaluation T), e.app T x = G.identity T x := by
  refine ⟨{
    app T := ConcreteCategory.ofHom (TypeCat.Fun.mk fun x ↦ G.identity T x)
    naturality T T' f := by
      ext x
      exact (G.arrows_map_identity f x).symm }, fun _ _ ↦ rfl, fun e he ↦ ?_⟩
  ext T x
  exact he T x

/-- There is exactly one natural transformation from arrows to arrows that takes an arrow to its
inverse. -/
@[stacks 06K5 "inverse"]
theorem existsUnique_inverse (G : GroupoidInFunctors.{u, v, w} C) :
    ∃! i : G.arrows ⟶ G.arrows,
      ∀ (T : C) (a : G.arrows.obj T), i.app T a = inverseArrow G T a := by
  refine ⟨{
    app T := ConcreteCategory.ofHom (TypeCat.Fun.mk fun a ↦ inverseArrow G T a)
    naturality T T' f := by
      ext a
      exact (G.arrows_map_inverseArrow f a).symm }, fun _ _ ↦ rfl, fun i hi ↦ ?_⟩
  ext T a
  exact hi T a

add_to_stacks 06KB "quotient category" CategoryTheory.Grothendieck
add_to_sga "7 VI 1.1(a)" CategoryTheory.Grothendieck
add_to_stacks 06KB "projection" CategoryTheory.Grothendieck.forget
add_to_sga "4 I 8.3.2" "more general" CategoryTheory.Grothendieck.forget

end Deformation
