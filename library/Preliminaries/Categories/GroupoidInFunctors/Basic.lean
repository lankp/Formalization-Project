/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Deformation/Groupoid/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Types.Basic
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Preliminaries.Categories.FiberedInGroupoids

/-!
# Groupoids in functors on an arbitrary category

A groupoid in functors on a category is a groupoid object in the category of
set-valued functors. This file gives the definition, the identity and inverse maps, when such a
groupoid is representable, and the quotient of a groupoid in functors.

## Main definitions

* `GroupoidInFunctors` is a groupoid in type-valued functors on a category.
* `GroupoidInFunctors.Evaluation` is its groupoid after evaluation at an object.
* `GroupoidInFunctors.Hom` is a morphism of groupoids in functors.
* `GroupoidInFunctors.Hom.evaluation` is the induced functor between evaluated
  groupoids.
* `inverseArrow` is the inverse of an arrow in an evaluated groupoid.

## Main results

* `PointwiseGroupoid.source_comp` and `PointwiseGroupoid.target_comp` compute the source and
  the target of a composite: the composite of a composable pair has the source of the second
  arrow and the target of the first.
* `existsUnique_identity` gives the unique natural identity map.
* `existsUnique_inverse` gives the unique natural inverse map.

## Implementation notes

### Groupoids in functors

The pointwise groupoid condition is expressed using the groupoid whose morphisms from `x`
to `y` are arrows with source `x` and target `y`.  The groupoid structure is placed under
`Nonempty`: thus identities and inverses remain properties determined by the five pieces of
data in the source, rather than additional data.  `Evaluation`, `evaluationArrowEquiv`, and
`evaluationArrowEquiv_comp` expose the evaluated groupoid and identify its arrows and
composition with the source data.

Morphisms are recorded by their maps on objects and arrows and preservation of source, target,
identity, and composition.  `Hom.evaluation` constructs the functor required in the source;
`Hom.evaluation_obj` and `Hom.evaluation_map_arrow` characterize its object and arrow maps.
The resulting type carries the category structure specified in the source.

### Identity and inverse for a groupoid in functors

The two uniqueness assertions are independent, so identity and inverse are stated
separately. The pointwise identity is `GroupoidInFunctors.identity`; `inverseArrow`
uses the equivalence between evaluated morphisms and elements of the arrow functor.

### Representable groupoids in functors

The notation \(\underline U\) in the source is implemented by the covariant representable
functor `uliftCoyoneda.obj (op U)`.  The universe lift permits the functors to take values in
a larger universe.  By the covariant Yoneda embedding, the source and target natural
transformations are induced by morphisms `U ⟶ R`; consequently the pushout in the source is
exactly `HasPushout source target`.

The pointwise groupoid law is included in a presentation, while `IsRepresentable` asks for a
categorical isomorphism rather than an equality, as in the source definition.

### Quotients of groupoids in functors

The quotient category is Mathlib's `Grothendieck (evaluationFunctor G)`;
its projection is `Grothendieck.forget (evaluationFunctor G)`. These
existing constructions are adopted directly. The quotient morphism sends
`(T, x)` to `(T, x)`, and an arrow over `f` to the arrow over `f`
whose fiber component is the identity of the transported element.
The evaluation functors have implicit reducibility so their pointwise
groupoid instances and the canonical object and arrow descriptions
remain available to clients.

## References

* [Stacks Project, Tag 06K3](https://stacks.math.columbia.edu/tag/06K3)
* [Stacks Project, Tag 06K5](https://stacks.math.columbia.edu/tag/06K5)
* [Stacks Project, Tag 06K6](https://stacks.math.columbia.edu/tag/06K6)
* [Stacks Project, Tag 06KB](https://stacks.math.columbia.edu/tag/06KB)
-/

@[expose] public section

namespace Deformation

/-! ### Groupoids in functors -/

section
open CategoryTheory
universe u v w

/-- The assertion that source, target, and composition make `U` and `R` into a groupoid.

The order in the input of `comp` is `(f, g)` when the categorical composite is `g ≫ f`.
-/
structure PointwiseGroupoid {U R : Type w} (source target : R → U)
    (comp : { p : R × R // source p.1 = target p.2 } → R) where
  /-- A groupoid structure on the set of objects. -/
  groupoid : Groupoid.{w} U
  /-- An identification of its morphisms with the arrows having the prescribed endpoints. -/
  arrowEquiv : ∀ x y,
    (@Quiver.Hom U groupoid.toCategory.toQuiver x y) ≃
      { a : R // source a = x ∧ target a = y }
  /-- Categorical composition agrees with the specified composition map. -/
  comp_eq : ∀ {x y z : U}
    (g : @Quiver.Hom U groupoid.toCategory.toQuiver x y)
    (f : @Quiver.Hom U groupoid.toCategory.toQuiver y z),
    (arrowEquiv x z (@CategoryStruct.comp U groupoid.toCategory.toCategoryStruct x y z g f)).1 =
      comp ⟨((arrowEquiv y z f).1, (arrowEquiv x y g).1),
        (arrowEquiv y z f).2.1.trans (arrowEquiv x y g).2.2.symm⟩

namespace PointwiseGroupoid

variable {U R : Type w} {source target : R → U}
  {comp : { p : R × R // source p.1 = target p.2 } → R}

/-- The given composition map computes categorical composition: for a composable pair
`(a, b)`, that is one with `source a = target b`, the categorical composite of
`b : source b ⟶ target b` with `a : target b ⟶ target a` is the arrow `comp (a, b)`. -/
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

/-- The composite of a composable pair has the source of its second arrow. -/
theorem source_comp (H : PointwiseGroupoid source target comp)
    (a b : R) (hab : source a = target b) :
    source (comp ⟨(a, b), hab⟩) = source b := by
  rw [← H.comp_eq_arrowEquiv_comp a b hab]
  exact (H.arrowEquiv (source b) (target a) _).2.1

/-- The composite of a composable pair has the target of its first arrow. -/
theorem target_comp (H : PointwiseGroupoid source target comp)
    (a b : R) (hab : source a = target b) :
    target (comp ⟨(a, b), hab⟩) = target a := by
  rw [← H.comp_eq_arrowEquiv_comp a b hab]
  exact (H.arrowEquiv (source b) (target a) _).2.2

end PointwiseGroupoid

/-- The functor of composable pairs of arrows.  A pair `(f, g)` is composable when the source
of `f` is the target of `g`. -/
@[implicit_reducible]
def composableArrows {C : Type u} [Category.{v} C]
    (U R : Functor.{v, w} C (Type w)) (source target : R ⟶ U) :
    Functor.{v, w} C (Type w) where
  obj T := { p : R.obj T × R.obj T // source.app T p.1 = target.app T p.2 }
  map {X Y} f := ↾ fun p => ⟨(R.map f p.1.1, R.map f p.1.2), by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, p.2]⟩
  map_id X := by ext p <;> simp
  map_comp f g := by ext p <;> simp

/-- A groupoid in functors on `C`: functors of objects and arrows with natural source, target,
and composition maps which give a groupoid after evaluation at every object of `C`. -/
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
  /-- Evaluation at every object is a groupoid. -/
  pointwiseGroupoid : ∀ T, Nonempty (PointwiseGroupoid (source.app T) (target.app T)
    (fun p ↦ comp.app T p))

namespace GroupoidInFunctors

/-- A chosen witness for the groupoid obtained by evaluating `G` at `T`.  Its observable
category structure is exposed through `Evaluation` and `evaluationArrowEquiv`. -/
noncomputable def pointwiseData {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors C) (T : C) :
    PointwiseGroupoid (G.source.app T) (G.target.app T) (fun p ↦ G.comp.app T p) :=
  Classical.choice (G.pointwiseGroupoid T)

/-- The groupoid obtained by evaluating a groupoid in functors at `T`. -/
@[implicit_reducible]
def Evaluation {C : Type u} [Category.{v} C] (G : GroupoidInFunctors C) (T : C) :=
  G.objects.obj T

/-- The groupoid structure on the evaluation of a groupoid in functors at `T`. -/
noncomputable instance evaluationGroupoid {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors C) (T : C) : Groupoid.{w} (G.Evaluation T) :=
  (G.pointwiseData T).groupoid

/-- Arrows in the evaluated groupoid are precisely elements of the arrow functor with the
given source and target. -/
noncomputable def evaluationArrowEquiv {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors C) (T : C) (x y : G.Evaluation T) :
    (x ⟶ y) ≃ { a : G.arrows.obj T // G.source.app T a = x ∧ G.target.app T a = y } :=
  (G.pointwiseData T).arrowEquiv x y

/-- The composite of two composable arrows in a groupoid in functors. -/
@[implicit_reducible]
def compose {C : Type u} [Category.{v} C] (G : GroupoidInFunctors C) (T : C)
    (a b : G.arrows.obj T) (h : G.source.app T a = G.target.app T b) : G.arrows.obj T :=
  G.comp.app T (show { p : G.arrows.obj T × G.arrows.obj T //
    G.source.app T p.1 = G.target.app T p.2 } from ⟨(a, b), h⟩)

/-- The arrow representing an identity in an evaluated groupoid. -/
noncomputable def identity {C : Type u} [Category.{v} C] (G : GroupoidInFunctors C)
    (T : C) (x : G.Evaluation T) : G.arrows.obj T :=
  (G.evaluationArrowEquiv T x x (𝟙 x)).1

/-- The identity of `x` in the evaluated groupoid corresponds to the arrow
`GroupoidInFunctors.identity T x`. -/
@[simp]
theorem evaluationArrowEquiv_id {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors C) (T : C) (x : G.Evaluation T) :
    (G.evaluationArrowEquiv T x x (𝟙 x)).1 = G.identity T x := rfl

/-- The specified composition map represents categorical composition in every evaluation. -/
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
  map_source : ∀ (T : C) (a : G.arrows.obj T),
    H.source.app T (mapArrows.app T a) = mapObjects.app T (G.source.app T a)
  map_target : ∀ (T : C) (a : G.arrows.obj T),
    H.target.app T (mapArrows.app T a) = mapObjects.app T (G.target.app T a)
  map_id : ∀ (T : C) (x : G.Evaluation T),
    mapArrows.app T (G.identity T x) = H.identity T (mapObjects.app T x)
  map_comp : ∀ (T : C) (a b : G.arrows.obj T)
      (h : G.source.app T a = G.target.app T b),
    H.compose T (mapArrows.app T a) (mapArrows.app T b)
        ((map_source T a).trans ((congrArg (mapObjects.app T) h).trans (map_target T b).symm)) =
      mapArrows.app T (G.compose T a b h)

/-- Evaluation of a morphism of groupoids in functors is the functor specified in the source
definition. -/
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

/-- On objects, the evaluation of a morphism of groupoids in functors is its map on objects. -/
@[simp]
theorem Hom.evaluation_obj {C : Type u} [Category.{v} C]
    {G H : GroupoidInFunctors C} (F : Hom G H) (T : C) (x : G.Evaluation T) :
    (F.evaluation T).obj x = F.mapObjects.app T x := rfl

/-- The arrow map of `Hom.evaluation` is the given map on the arrow functors. -/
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

/-- Groupoids in functors on `C` and their morphisms form a category. -/
instance {C : Type u} [Category.{v} C] : Category (GroupoidInFunctors C) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := by ext <;> simp
  comp_id f := by ext <;> simp
  assoc f g h := by ext <;> simp

end GroupoidInFunctors

end

/-! ### Identity and inverse for a groupoid in functors -/

section
open CategoryTheory
universe u v w

private abbrev EvalHom {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors.{u, v, w} C) (T : C) (x y : G.Evaluation T) :=
  @Quiver.Hom (G.Evaluation T) (G.evaluationGroupoid T).toCategory.toQuiver x y

private noncomputable def evalMap {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors.{u, v, w} C) {T T' : C} (f : T ⟶ T')
    {x y : G.Evaluation T} (g : EvalHom G T x y) :
    EvalHom G T' (G.objects.map f x) (G.objects.map f y) := by
  let a := G.evaluationArrowEquiv T x y g
  exact (G.evaluationArrowEquiv T' (G.objects.map f x) (G.objects.map f y)).symm
    ⟨G.arrows.map f a.1,
      by simp [a.2.1],
      by simp [a.2.2]⟩

private theorem evalMap_comp {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors.{u, v, w} C) {T T' : C} (f : T ⟶ T')
    {x y z : G.Evaluation T} (g : EvalHom G T x y) (h : EvalHom G T y z) :
    evalMap G f (g ≫ h) = evalMap G f g ≫ evalMap G f h := by
  apply (G.evaluationArrowEquiv T' (G.objects.map f x) (G.objects.map f z)).injective
  apply Subtype.ext
  let a := G.evaluationArrowEquiv T x y g
  let b := G.evaluationArrowEquiv T y z h
  let D := composableArrows G.objects G.arrows G.source G.target
  let p : D.obj T := ⟨(b.1, a.1), b.2.1.trans a.2.2.symm⟩
  simp only [evalMap, Equiv.apply_symm_apply]
  rw [G.evaluationArrowEquiv_comp, G.evaluationArrowEquiv_comp]
  simp only [GroupoidInFunctors.compose]
  simp only [Equiv.apply_symm_apply]
  exact (NatTrans.naturality_apply G.comp f p).symm

private noncomputable def evalFunctor {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors.{u, v, w} C) {T T' : C} (f : T ⟶ T') :
    G.Evaluation T ⥤ G.Evaluation T' where
  obj := G.objects.map f
  map := evalMap G f
  map_id x := by
    let := G.evaluationGroupoid T'
    let b := evalMap G f (𝟙 x)
    have hb : b = b ≫ b := by
      simpa [b] using (evalMap_comp G f (𝟙 x) (𝟙 x))
    calc
      b = b ≫ 𝟙 _ := by simp
      _ = b ≫ (b ≫ Groupoid.inv b) := by rw [Groupoid.comp_inv]
      _ = (b ≫ b) ≫ Groupoid.inv b := by rw [Category.assoc]
      _ = b ≫ Groupoid.inv b := by rw [← hb]
      _ = 𝟙 _ := Groupoid.comp_inv b
  map_comp g h := evalMap_comp G f g h

/-- The map on arrows along `f` sends the identity arrow at `x` to the identity arrow at
`G.objects.map f x`. -/
public theorem evalMap_identity {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors.{u, v, w} C) {T T' : C} (f : T ⟶ T')
    (x : G.Evaluation T) :
    G.arrows.map f (G.identity T x) = G.identity T' (G.objects.map f x) := by
  let := G.evaluationGroupoid T
  let := G.evaluationGroupoid T'
  have h := (evalFunctor G f).map_id x
  have h' := congrArg
    (fun g : EvalHom G T' (G.objects.map f x) (G.objects.map f x) =>
      (G.evaluationArrowEquiv T' (G.objects.map f x) (G.objects.map f x) g).1) h
  simp only [evalFunctor] at h'
  simpa only [evalMap, Equiv.apply_symm_apply, GroupoidInFunctors.identity] using h'

/-- The inverse of an arrow in the groupoid obtained by evaluating a groupoid in functors. -/
public noncomputable def inverseArrow {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors.{u, v, w} C) (T : C) (a : G.arrows.obj T) :
    G.arrows.obj T := by
  letI := G.evaluationGroupoid T
  exact (G.evaluationArrowEquiv T (G.target.app T a) (G.source.app T a)
    (Groupoid.inv ((G.evaluationArrowEquiv T (G.source.app T a)
      (G.target.app T a)).symm ⟨a, rfl, rfl⟩))).1

/-- The inverse of an arrow has the target of the arrow as source and its source as target. -/
private theorem inverseArrow_source_target {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors.{u, v, w} C) (T : C) (a : G.arrows.obj T) :
    G.source.app T (inverseArrow G T a) = G.target.app T a ∧
      G.target.app T (inverseArrow G T a) = G.source.app T a := by
  let := G.evaluationGroupoid T
  unfold inverseArrow
  exact (G.evaluationArrowEquiv T _ _ _).2

/-- The source of the inverse of an arrow is the target of that arrow. -/
public theorem inverseArrow_source {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors.{u, v, w} C) (T : C) (a : G.arrows.obj T) :
    G.source.app T (inverseArrow G T a) = G.target.app T a :=
  (inverseArrow_source_target G T a).1

/-- The target of the inverse of an arrow is the source of that arrow. -/
public theorem inverseArrow_target {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors.{u, v, w} C) (T : C) (a : G.arrows.obj T) :
    G.target.app T (inverseArrow G T a) = G.source.app T a :=
  (inverseArrow_source_target G T a).2

/-- Composition commutes with transport along morphisms of the base. -/
public theorem compose_natural {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors.{u, v, w} C) {T T' : C} (f : T ⟶ T')
    (a b : G.arrows.obj T) (h : G.source.app T a = G.target.app T b)
    (h' : G.source.app T' (G.arrows.map f a) = G.target.app T' (G.arrows.map f b)) :
    G.arrows.map f (G.compose T a b h) =
      G.compose T' (G.arrows.map f a) (G.arrows.map f b) h' := by
  exact (NatTrans.naturality_apply G.comp f
    (⟨(a, b), h⟩ : { p : G.arrows.obj T × G.arrows.obj T //
      G.source.app T p.1 = G.target.app T p.2 })).symm

/-- Inverses commute with transport along morphisms of the base. -/
public theorem evalMap_inverse {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors.{u, v, w} C) {T T' : C} (f : T ⟶ T')
    (a : G.arrows.obj T) :
    G.arrows.map f (inverseArrow G T a) =
      inverseArrow G T' (G.arrows.map f a) := by
  let := G.evaluationGroupoid T
  let := G.evaluationGroupoid T'
  let x := G.source.app T a
  let y := G.target.app T a
  let b := inverseArrow G T a
  let a' := G.arrows.map f a
  let b' := G.arrows.map f b
  let x' := G.source.app T' a'
  let y' := G.target.app T' a'
  have hax : x' = G.objects.map f x := by
    simp [x', a', x]
  have hay : y' = G.objects.map f y := by
    simp [y', a', y]
  have hbx : G.source.app T' b' = y' := by
    calc
      G.source.app T' b' = G.objects.map f (G.source.app T b) :=
        NatTrans.naturality_apply G.source f b
      _ = G.objects.map f y := congrArg (G.objects.map f) (inverseArrow_source G T a)
      _ = y' := hay.symm
  have hby : G.target.app T' b' = x' := by
    calc
      G.target.app T' b' = G.objects.map f (G.target.app T b) :=
        NatTrans.naturality_apply G.target f b
      _ = G.objects.map f x := congrArg (G.objects.map f) (inverseArrow_target G T a)
      _ = x' := hax.symm
  let := G.evaluationGroupoid T'
  let qa := G.evaluationArrowEquiv T' x' y'
  let qi := G.evaluationArrowEquiv T' y' x'
  let fa := qa.symm ⟨a', rfl, rfl⟩
  let fb := qi.symm ⟨b', hbx, hby⟩
  have hs : G.source.app T a = G.target.app T b := by
    rw [inverseArrow_target]
  have hc : G.compose T a b hs = G.identity T y := by
    let := G.evaluationGroupoid T
    let q := G.evaluationArrowEquiv T x y
    let f₀ := q.symm ⟨a, rfl, rfl⟩
    have h := congrArg
      (fun g : EvalHom G T y y => (G.evaluationArrowEquiv T y y g).1)
      (Groupoid.inv_comp f₀)
    change G.compose T a (inverseArrow G T a) _ = G.identity T y
    simpa only [G.evaluationArrowEquiv_comp, G.evaluationArrowEquiv_id,
      GroupoidInFunctors.compose, inverseArrow, x, y, q, f₀,
      Equiv.apply_symm_apply] using h
  have hcat : @CategoryStruct.comp (G.Evaluation T')
      (G.evaluationGroupoid T').toCategory.toCategoryStruct y' x' y' fb fa =
      @CategoryStruct.id (G.Evaluation T')
        (G.evaluationGroupoid T').toCategory.toCategoryStruct y' := by
    apply (G.evaluationArrowEquiv T' y' y').injective
    apply Subtype.ext
    simp only [G.evaluationArrowEquiv_comp, G.evaluationArrowEquiv_id]
    simp only [Equiv.apply_symm_apply, qa, qi, fa, fb]
    have hcomp := compose_natural G f a b hs hby.symm
    calc
      G.compose T' a' b' hby.symm = G.arrows.map f (G.compose T a b hs) := hcomp.symm
      _ = G.arrows.map f (G.identity T y) := congrArg (G.arrows.map f) hc
      _ = G.identity T' (G.objects.map f y) := evalMap_identity G f y
      _ = G.identity T' y' := congrArg (G.identity T') hay.symm
  have hinv : fb = Groupoid.inv fa := by
    calc
      fb = fb ≫ 𝟙 _ := by simp
      _ = fb ≫ (fa ≫ Groupoid.inv fa) := by rw [Groupoid.comp_inv]
      _ = (fb ≫ fa) ≫ Groupoid.inv fa := by rw [← Category.assoc]
      _ = 𝟙 _ ≫ Groupoid.inv fa := by rw [hcat]
      _ = Groupoid.inv fa := by simp
  have h := congrArg (fun g : EvalHom G T' y' x' => (qi g).1) hinv
  simpa only [Equiv.apply_symm_apply, inverseArrow, a', b', b, fa, fb, qa, qi,
    x', y'] using h

/-- Pointwise identities uniquely assemble into a natural transformation from objects
to arrows. -/
@[stacks 06K5 "identity"]
public theorem existsUnique_identity {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors.{u, v, w} C) :
    ∃! e : G.objects ⟶ G.arrows,
      ∀ (T : C) (x : G.Evaluation T), e.app T x = G.identity T x := by
  refine ⟨{
    app T := ConcreteCategory.ofHom (TypeCat.Fun.mk fun x => G.identity T x)
    naturality := by
      intro T T' f
      ext x
      change G.identity T' (G.objects.map f x) = G.arrows.map f (G.identity T x)
      exact (evalMap_identity G f x).symm
  }, ?_, ?_⟩
  · intro T x; rfl
  · intro e' he'; ext T x; exact he' T x

/-- Pointwise inverses uniquely assemble into a natural transformation of the arrow
functor. -/
@[stacks 06K5 "inverse"]
public theorem existsUnique_inverse {C : Type u} [Category.{v} C]
    (G : GroupoidInFunctors.{u, v, w} C) :
    ∃! i : G.arrows ⟶ G.arrows,
      ∀ (T : C) (a : G.arrows.obj T), i.app T a = inverseArrow G T a := by
  refine ⟨{
    app T := ConcreteCategory.ofHom (TypeCat.Fun.mk fun a => inverseArrow G T a)
    naturality := by
      intro T T' f
      ext a
      change inverseArrow G T' (G.arrows.map f a) =
        G.arrows.map f (inverseArrow G T a)
      exact (evalMap_inverse G f a).symm
  }, ?_, ?_⟩
  · intro T a; rfl
  · intro i' hi'; ext T a; exact hi' T a

end

/-! ### Quotients of groupoids in functors -/

section
open CategoryTheory
universe u v w

add_to_stacks 06KB "quotient category" CategoryTheory.Grothendieck
add_to_sga "7 VI 1.1(a)" CategoryTheory.Grothendieck
add_to_stacks 06KB "projection" CategoryTheory.Grothendieck.forget
add_to_sga "4 I 8.3.2" "more general" CategoryTheory.Grothendieck.forget

end

end Deformation
