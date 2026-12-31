/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/Colimit/RelativelyPerfectDiagram.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The strictification of a pseudofunctor to categories

A pseudofunctor `F` from a category `I` to categories is equivalent to a functor `G`. The objects of
`G i` are the presentations `(j, a, X)` of an object, with `a : j ⟶ i` and `X` in `F j`, and the
morphisms are those of `F i` between the objects `F a X`.

## Main definitions

* `CategoryTheory.Pseudofunctor.Strictification.strictDiagram`: the functor `G`
* `CategoryTheory.Pseudofunctor.Strictification.canonicalStageEquivalence`: the equivalence of `G i`
  and `F i`
* `CategoryTheory.Pseudofunctor.Strictification.canonicalTransitionIso`: the compatibility of the
  equivalences with the functors along a morphism of `I`

## Main results

* `CategoryTheory.Pseudofunctor.Strictification.canonicalTransition_id`,
  `CategoryTheory.Pseudofunctor.Strictification.canonicalTransition_comp`: the coherence of
  `canonicalTransitionIso`
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor

section Conjugation

variable {B : Type*} [Bicategory B] (F : B ⥤ᵖ Cat) {i j j' k l : B}

/-- `F` sends the components of the transport along an equality of morphisms to transports. -/
lemma map₂_eqToHom_app {f g : i ⟶ j} (h : f = g) (X : F.obj i) :
    (F.map₂ (eqToHom h)).toNatTrans.app X =
      eqToHom (congrArg (fun a ↦ (F.map a).toFunctor.obj X) h) := by
  subst h
  simp

variable [Strict B]

/-- The inverse composition isomorphism of `F` at `𝟙 j` and `f` is the image of the unit
isomorphism, up to the transport along `𝟙 j ≫ f = f`. -/
lemma mapComp_id_inv_app (f : j ⟶ i) (X : F.obj j) :
    (F.mapComp (𝟙 j) f).inv.toNatTrans.app X =
      (F.map f).toFunctor.map ((F.mapId j).hom.toNatTrans.app X) ≫
        eqToHom (by rw [Strict.id_comp]; rfl) := by
  simp [mapComp_id_left_inv_app, Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom]

/-- The associativity of the composition isomorphisms of `F` on components, up to the transport
along associativity. -/
lemma map_mapComp_hom_app_mapComp_inv_app (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ l) (X : F.obj i) :
    (F.map h).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app X) ≫
        (F.mapComp g h).inv.toNatTrans.app ((F.map f).toFunctor.obj X) ≫
        (F.mapComp f (g ≫ h)).inv.toNatTrans.app X =
      (F.mapComp (f ≫ g) h).inv.toNatTrans.app X ≫ eqToHom (by rw [Strict.assoc]) := by
  rw [mapComp_assoc_right_inv_app]
  simp [Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom, ← Functor.map_comp_assoc]

/-- Conjugating the image of a morphism `m` along an identity by the composition isomorphisms of
`F` gives `m`, up to the transport along `f ≫ 𝟙 i = f`. -/
lemma mapComp_hom_app_map_id_mapComp_inv_app (f : j ⟶ i) (f' : j' ⟶ i) {X : F.obj j}
    {X' : F.obj j'} (m : (F.map f).toFunctor.obj X ⟶ (F.map f').toFunctor.obj X') :
    (F.mapComp f (𝟙 i)).hom.toNatTrans.app X ≫ (F.map (𝟙 i)).toFunctor.map m ≫
        (F.mapComp f' (𝟙 i)).inv.toNatTrans.app X' =
      eqToHom (by rw [Strict.comp_id]) ≫ m ≫ eqToHom (by rw [Strict.comp_id]) := by
  simp [mapComp_id_right_hom_app, mapComp_id_right_inv_app, Strict.rightUnitor_eqToIso,
    PrelaxFunctor.map₂_eqToHom, ← NatTrans.naturality_assoc]

/-- Conjugating the image of a morphism `m` along a composite by the composition isomorphisms of
`F` is conjugating it along each morphism in turn, up to the transport along associativity. -/
lemma mapComp_hom_app_map_comp_mapComp_inv_app (f : j ⟶ i) (f' : j' ⟶ i) (g : i ⟶ k) (h : k ⟶ l)
    {X : F.obj j} {X' : F.obj j'}
    (m : (F.map f).toFunctor.obj X ⟶ (F.map f').toFunctor.obj X') :
    (F.mapComp f (g ≫ h)).hom.toNatTrans.app X ≫ (F.map (g ≫ h)).toFunctor.map m ≫
        (F.mapComp f' (g ≫ h)).inv.toNatTrans.app X' =
      eqToHom (by rw [Strict.assoc]) ≫
        ((F.mapComp (f ≫ g) h).hom.toNatTrans.app X ≫
          (F.map h).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app X ≫
            (F.map g).toFunctor.map m ≫ (F.mapComp f' g).inv.toNatTrans.app X') ≫
          (F.mapComp (f' ≫ g) h).inv.toNatTrans.app X') ≫
        eqToHom (by rw [Strict.assoc]) := by
  rw [← NatIso.naturality_2 (Cat.Hom.toNatIso (F.mapComp g h)) m]
  simp [Cat.Hom.toNatIso, mapComp_assoc_right_hom_app_assoc, mapComp_assoc_right_inv_app,
    Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom]

/-- The composition isomorphism of `F` at `𝟙 j` and `f`, followed by the image of the unit
isomorphism, is the transport along `𝟙 j ≫ f = f`. -/
lemma mapComp_id_hom_app_map_mapId_hom_app (f : j ⟶ i) (X : F.obj j) :
    (F.mapComp (𝟙 j) f).hom.toNatTrans.app X ≫
        (F.map f).toFunctor.map ((F.mapId j).hom.toNatTrans.app X) =
      eqToHom (by rw [Strict.id_comp]; rfl) := by
  simp [mapComp_id_left_hom_app, Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom,
    ← Functor.map_comp]

/-- The image of the inverse unit isomorphism of `F` at `i`, followed by the inverse composition
isomorphism at `𝟙 i` and `g`, is the transport along `𝟙 i ≫ g = g`. -/
lemma map_mapId_inv_app_mapComp_id_inv_app (g : i ⟶ k) (Y : F.obj i) :
    (F.map g).toFunctor.map ((F.mapId i).inv.toNatTrans.app Y) ≫
        (F.mapComp (𝟙 i) g).inv.toNatTrans.app Y =
      eqToHom (by rw [Strict.id_comp]; rfl) := by
  simp [mapComp_id_left_inv_app, Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom,
    ← Functor.map_comp_assoc]

/-- For `f' = f`, the composition isomorphism of `F` at `f'` and `g`, the inverse unit isomorphism
and the inverse composition isomorphisms at `𝟙 i` and `g` and at `f` and `g` compose to a
transport. -/
lemma eqToHom_mapComp_id_mapComp_inv_app {f f' : j ⟶ i} (h : f' = f) (g : i ⟶ k) (X : F.obj j)
    {Z : F.obj k} (hZ : Z = (F.map (f' ≫ g)).toFunctor.obj X) :
    eqToHom hZ ≫ ((F.mapComp f' g).hom.toNatTrans.app X ≫
        (F.map g).toFunctor.map ((F.mapId i).inv.toNatTrans.app ((F.map f').toFunctor.obj X)) ≫
        (F.mapComp (𝟙 i) g).inv.toNatTrans.app ((F.map f').toFunctor.obj X)) ≫
      eqToHom (congrArg (fun a ↦ (F.map a).toFunctor.obj ((F.map f').toFunctor.obj X))
        (Strict.id_comp g)) ≫
      (F.map g).toFunctor.map (eqToHom (congrArg (fun a ↦ (F.map a).toFunctor.obj X) h)) ≫
      (F.mapComp f g).inv.toNatTrans.app X =
        eqToHom (by rw [hZ, h]) := by
  subst h
  rw [map_mapId_inv_app_mapComp_id_inv_app]
  simp

end Conjugation

namespace Strictification

universe uIndex vIndex uObj vHom

variable {Index : Type uIndex} [Category.{vIndex} Index]
variable (diagram : LocallyDiscrete Index ⥤ᵖ Cat.{vHom, uObj})

/-- A presentation of an object at `stage`: an index `origin`, an arrow `origin ⟶ stage`, and an
object of the category of `diagram` at `origin`. -/
structure Presentation (stage : Index) where
  /-- The index at which the object is given. -/
  origin : Index
  /-- The arrow from the origin to the stage. -/
  arrow : origin ⟶ stage
  /-- The object of the category of `diagram` at the origin. -/
  object : diagram.obj ⟨origin⟩

/-- The object of `diagram` at `stage` presented by `object`: the image of its object under the
transition functor along its arrow. -/
abbrev evaluationObj {stage : Index} (object : Presentation diagram stage) :
    diagram.obj ⟨stage⟩ :=
  (diagram.map object.arrow.toLoc).toFunctor.obj object.object

/-- The category of presentations at `stage`, whose morphisms are those of `diagram` at `stage`
between the presented objects. -/
abbrev Stage (stage : Index) :=
  InducedCategory (diagram.obj ⟨stage⟩) (evaluationObj diagram (stage := stage))

/-- The fully faithful functor from `Stage diagram stage` to the category of `diagram` at `stage`
sending a presentation to the object it presents. -/
abbrev evaluation (stage : Index) : Stage diagram stage ⥤ diagram.obj ⟨stage⟩ :=
  inducedFunctor (evaluationObj diagram)

/-- Evaluation of presentations is full. -/
instance evaluation_full (stage : Index) : (evaluation diagram stage).Full :=
  inferInstanceAs (inducedFunctor (evaluationObj diagram (stage := stage))).Full

/-- Evaluation of presentations is faithful. -/
instance evaluation_faithful (stage : Index) : (evaluation diagram stage).Faithful :=
  inferInstanceAs (inducedFunctor (evaluationObj diagram (stage := stage))).Faithful

/-- Evaluation of presentations is essentially surjective: every object is presented by itself
along the identity of `stage`. -/
instance evaluation_essSurj (stage : Index) : (evaluation diagram stage).EssSurj where
  mem_essImage object := by
    refine ⟨⟨stage, 𝟙 stage, object⟩, ?_⟩
    exact ⟨(Cat.Hom.toNatIso (diagram.mapId ⟨stage⟩)).app object⟩

/-- The transport of a presentation along an arrow `source ⟶ target`, composing its arrow with
the given one. -/
abbrev pushObject {source target : Index} (arrow : source ⟶ target)
    (object : Stage diagram source) : Stage diagram target :=
  ⟨object.origin, object.arrow ≫ arrow, object.object⟩

/-- The isomorphism between the object presented by `pushObject diagram arrow object` and the
image under the transition functor along `arrow` of the object presented by `object`, given by
the composition isomorphism of `diagram`. -/
def comparison {source target : Index} (arrow : source ⟶ target)
    (object : Stage diagram source) :
    (evaluation diagram target).obj (pushObject diagram arrow object) ≅
      (diagram.map arrow.toLoc).toFunctor.obj ((evaluation diagram source).obj object) :=
  (Cat.Hom.toNatIso (diagram.mapComp object.arrow.toLoc arrow.toLoc)).app object.object

/-- The functor `Stage diagram source ⥤ Stage diagram target` induced by an arrow: `pushObject`
on objects, and the transition functor conjugated by `comparison` on morphisms. -/
def push {source target : Index} (arrow : source ⟶ target) :
    Stage diagram source ⥤ Stage diagram target where
  obj := pushObject diagram arrow
  map {first second} morphism := InducedCategory.homMk
    ((comparison diagram arrow first).hom ≫
      (diagram.map arrow.toLoc).toFunctor.map morphism.hom ≫
      (comparison diagram arrow second).inv)
  map_id object := by
    apply InducedCategory.hom_ext
    calc
      _ = (comparison diagram arrow object).hom ≫ 𝟙 _ ≫
          (comparison diagram arrow object).inv :=
        congrArg (fun value ↦ (comparison diagram arrow object).hom ≫ value ≫
          (comparison diagram arrow object).inv)
          ((diagram.map arrow.toLoc).toFunctor.map_id ((evaluation diagram source).obj object))
      _ = 𝟙 _ := by rw [Category.id_comp]; exact (comparison diagram arrow object).hom_inv_id
  map_comp first second := by
    apply InducedCategory.hom_ext
    simp

/-- Evaluation intertwines `push diagram arrow` with the transition functor of `diagram` along
`arrow`. -/
def pushEvaluationIso {source target : Index} (arrow : source ⟶ target) :
    push diagram arrow ⋙ evaluation diagram target ≅
      evaluation diagram source ⋙ (diagram.map arrow.toLoc).toFunctor :=
  NatIso.ofComponents (comparison diagram arrow) (by
    intro first second morphism
    dsimp [push, evaluation]
    simp)

/-- The underlying morphism of `eqToHom` in `Stage diagram stage` is `eqToHom` between the
presented objects. -/
lemma induced_eqToHom {stage : Index} {source target : Stage diagram stage}
    (equality : source = target) :
    (eqToHom equality).hom = eqToHom (congrArg (evaluationObj diagram) equality) := by
  subst target
  rfl

/-- Evaluation sends the components of the transport along an equality of functors to
transports. -/
lemma evaluation_map_eqToHom_app {stage : Index} {C : Type*} [Category* C]
    {G H : C ⥤ Stage diagram stage} (h : G = H) (X : C) :
    (evaluation diagram stage).map ((eqToHom h).app X) =
      eqToHom (congrArg (fun K : C ⥤ Stage diagram stage ↦ evaluationObj diagram (K.obj X)) h) := by
  subst h
  rfl

/-- Pushing a presentation along the identity returns it. -/
lemma pushObject_id (stage : Index) (object : Stage diagram stage) :
    pushObject diagram (𝟙 stage) object = object := by
  cases object
  simp [pushObject]

/-- Pushing a presentation along a composite is pushing it along each arrow in turn. -/
lemma pushObject_comp {source middle target : Index}
    (first : source ⟶ middle) (second : middle ⟶ target) (object : Stage diagram source) :
    pushObject diagram (first ≫ second) object =
      pushObject diagram second (pushObject diagram first object) := by
  simp [pushObject, Category.assoc]

/-- `push` along the identity is the identity functor. -/
lemma push_id (stage : Index) : push diagram (𝟙 stage) = 𝟭 (Stage diagram stage) := by
  refine CategoryTheory.Functor.ext (pushObject_id diagram stage) ?_
  intro source target morphism
  apply InducedCategory.hom_ext
  simp only [push, InducedCategory.homMk_hom, InducedCategory.comp_hom, induced_eqToHom]
  exact (diagram.mapComp_hom_app_map_id_mapComp_inv_app source.arrow.toLoc target.arrow.toLoc
    morphism.hom).trans (congrArg (_ ≫ morphism.hom ≫ ·)
      (induced_eqToHom diagram (pushObject_id diagram stage target).symm).symm)

/-- `push` along a composite is the composite of the `push` functors. -/
lemma push_comp {source middle target : Index}
    (first : source ⟶ middle) (second : middle ⟶ target) :
    push diagram (first ≫ second) = push diagram first ⋙ push diagram second := by
  refine CategoryTheory.Functor.ext (pushObject_comp diagram first second) ?_
  intro sourceObject targetObject morphism
  apply InducedCategory.hom_ext
  simp only [push, Functor.comp_map, InducedCategory.homMk_hom, InducedCategory.comp_hom,
    induced_eqToHom]
  exact (diagram.mapComp_hom_app_map_comp_mapComp_inv_app sourceObject.arrow.toLoc
    targetObject.arrow.toLoc first.toLoc second.toLoc morphism.hom).trans
      (congrArg (_ ≫ _ ≫ ·)
        (induced_eqToHom diagram (pushObject_comp diagram first second targetObject).symm).symm)

/-- The strictification of `diagram`: the functor `Index ⥤ Cat` sending a stage to
`Stage diagram stage` and an arrow to `push diagram arrow`. -/
def strictDiagram : Index ⥤ Cat.{vHom, max uIndex vIndex uObj} where
  obj stage := Cat.of (Stage diagram stage)
  map arrow := (push diagram arrow).toCatHom
  map_id stage := congrArg CategoryTheory.Functor.toCatHom (push_id diagram stage)
  map_comp first second :=
    congrArg CategoryTheory.Functor.toCatHom (push_comp diagram first second)

/-- The functor from the category of `diagram` at `stage` to `Stage diagram stage` presenting each
object along the identity of `stage`. -/
def canonicalInverse (stage : Index) : diagram.obj ⟨stage⟩ ⥤ Stage diagram stage where
  obj object := ⟨stage, 𝟙 stage, object⟩
  map morphism := InducedCategory.homMk
    ((diagram.map (𝟙 (LocallyDiscrete.mk stage))).toFunctor.map morphism)
  map_id object := by
    apply InducedCategory.hom_ext
    exact (diagram.map (𝟙 (LocallyDiscrete.mk stage))).toFunctor.map_id object
  map_comp first second := by
    apply InducedCategory.hom_ext
    exact (diagram.map (𝟙 (LocallyDiscrete.mk stage))).toFunctor.map_comp first second

/-- The isomorphism from the identity of `Stage diagram stage` to `evaluation` followed by
`canonicalInverse`, given by the unit isomorphism of `diagram`. -/
def canonicalUnitIso (stage : Index) :
    𝟭 (Stage diagram stage) ≅ evaluation diagram stage ⋙ canonicalInverse diagram stage :=
  NatIso.ofComponents
    (fun object ↦ InducedCategory.isoMk
      (((Cat.Hom.toNatIso (diagram.mapId ⟨stage⟩)).app
        ((evaluation diagram stage).obj object)).symm)) (by
      intro source target morphism
      apply InducedCategory.hom_ext
      exact (Cat.Hom.toNatIso (diagram.mapId ⟨stage⟩)).inv.naturality morphism.hom)

/-- The equivalence between `Stage diagram stage` and the category of `diagram` at `stage` with
functor `evaluation`, inverse `canonicalInverse`, and counit the unit isomorphism of `diagram`. -/
def canonicalStageEquivalence (stage : Index) :
    Stage diagram stage ≌ diagram.obj ⟨stage⟩ where
  functor := evaluation diagram stage
  inverse := canonicalInverse diagram stage
  unitIso := canonicalUnitIso diagram stage
  counitIso := Cat.Hom.toNatIso (diagram.mapId ⟨stage⟩)
  functor_unitIso_comp object :=
    (Cat.Hom.toNatIso (diagram.mapId ⟨stage⟩)).inv_hom_id_app
      ((evaluation diagram stage).obj object)

/-- Under the equivalences `canonicalStageEquivalence`, the transition functor of
`strictDiagram diagram` along `arrow` is isomorphic to that of `diagram`. -/
def canonicalTransitionIso {source target : Index} (arrow : source ⟶ target) :
    (canonicalStageEquivalence diagram source).inverse ⋙
        ((strictDiagram diagram).map arrow).toFunctor ⋙
        (canonicalStageEquivalence diagram target).functor ≅
      (diagram.map arrow.toLoc).toFunctor :=
  Functor.isoWhiskerLeft (canonicalStageEquivalence diagram source).inverse
      (pushEvaluationIso diagram arrow) ≪≫
    Functor.isoWhiskerRight (canonicalStageEquivalence diagram source).counitIso
      (diagram.map arrow.toLoc).toFunctor

/-- Under the equivalences `canonicalStageEquivalence`, the transition functor of
`strictDiagram diagram` along `arrow` agrees on objects with that of `diagram`. -/
lemma canonicalTransitionObject {source target : Index} (arrow : source ⟶ target)
    (object : diagram.obj ⟨source⟩) :
    ((canonicalStageEquivalence diagram source).inverse ⋙
      ((strictDiagram diagram).map arrow).toFunctor ⋙
      (canonicalStageEquivalence diagram target).functor).obj object =
        (diagram.map arrow.toLoc).toFunctor.obj object := by
  change (diagram.map (𝟙 source ≫ arrow).toLoc).toFunctor.obj object = _
  simp

/-- The components of `canonicalTransitionIso` are the `eqToHom` of the equalities
`canonicalTransitionObject`. -/
lemma canonicalTransitionIso_hom_app {source target : Index} (arrow : source ⟶ target)
    (object : diagram.obj ⟨source⟩) :
    (canonicalTransitionIso diagram arrow).hom.app object =
      eqToHom (canonicalTransitionObject diagram arrow object) :=
  diagram.mapComp_id_hom_app_map_mapId_hom_app arrow.toLoc object

/-- The unit coherence of `canonicalTransitionIso`: at the identity of `stage` it is the composite
of the identity transport of `strictDiagram diagram`, the counit of `canonicalStageEquivalence`
and the inverse unit isomorphism of `diagram`. -/
lemma canonicalTransition_id (stage : Index) (object : diagram.obj ⟨stage⟩) :
    let mapIdIso : ((strictDiagram diagram).map (𝟙 stage)).toFunctor ≅
        𝟭 ((strictDiagram diagram).obj stage) :=
      eqToIso (congrArg Cat.Hom.toFunctor ((strictDiagram diagram).map_id stage))
    (canonicalStageEquivalence diagram stage).functor.map
        (mapIdIso.hom.app ((canonicalStageEquivalence diagram stage).inverse.obj object)) ≫
      (canonicalStageEquivalence diagram stage).counitIso.hom.app object ≫
      (diagram.mapId ⟨stage⟩).inv.toNatTrans.app object =
        (canonicalTransitionIso diagram (𝟙 stage)).hom.app object := by
  intro mapIdIso
  rw [canonicalTransitionIso_hom_app]
  exact (congrArg (_ ≫ ·) ((Cat.Hom.toNatIso (diagram.mapId ⟨stage⟩)).hom_inv_id_app object)).trans
    ((Category.comp_id _).trans (evaluation_map_eqToHom_app diagram
      (congrArg Cat.Hom.toFunctor ((strictDiagram diagram).map_id stage)) _))

/-- The composition coherence of `canonicalTransitionIso`: along `first ≫ second` it is the
composite of the composition transport of `strictDiagram diagram`, the unit of
`canonicalStageEquivalence`, the isomorphisms along `second` and `first`, and the inverse
composition isomorphism of `diagram`. -/
lemma canonicalTransition_comp {source middle target : Index}
    (first : source ⟶ middle) (second : middle ⟶ target) (object : diagram.obj ⟨source⟩) :
    let mapCompIso : ((strictDiagram diagram).map (first ≫ second)).toFunctor ≅
        ((strictDiagram diagram).map first).toFunctor ⋙
          ((strictDiagram diagram).map second).toFunctor :=
      eqToIso (congrArg Cat.Hom.toFunctor ((strictDiagram diagram).map_comp first second))
    let representative := (canonicalStageEquivalence diagram source).inverse.obj object
    let intermediate := (canonicalStageEquivalence diagram middle).functor.obj
      (((strictDiagram diagram).map first).toFunctor.obj representative)
    (canonicalStageEquivalence diagram target).functor.map (mapCompIso.hom.app representative) ≫
      (canonicalStageEquivalence diagram target).functor.map
        (((strictDiagram diagram).map second).toFunctor.map
          ((canonicalStageEquivalence diagram middle).unitIso.hom.app
            (((strictDiagram diagram).map first).toFunctor.obj representative))) ≫
      (canonicalTransitionIso diagram second).hom.app intermediate ≫
      (diagram.map second.toLoc).toFunctor.map ((canonicalTransitionIso diagram first).hom.app
        object) ≫
      (diagram.mapComp first.toLoc second.toLoc).inv.toNatTrans.app object =
        (canonicalTransitionIso diagram (first ≫ second)).hom.app object := by
  intro mapCompIso representative intermediate
  rw [canonicalTransitionIso_hom_app, canonicalTransitionIso_hom_app,
    canonicalTransitionIso_hom_app]
  exact (congrArg (· ≫ _) (evaluation_map_eqToHom_app diagram
    (congrArg Cat.Hom.toFunctor ((strictDiagram diagram).map_comp first second)) _)).trans
      (diagram.eqToHom_mapComp_id_mapComp_inv_app (Strict.id_comp first.toLoc) second.toLoc
        object _)

end Strictification

end CategoryTheory.Pseudofunctor
