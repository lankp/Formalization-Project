/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Scheme/PullbackSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.Scheme.PullbackFunctor

/-!
# Pullback of descent data along a commutative square

## Main definitions

* `AlgebraicGeometry.DescentData.PullbackFunctor`: a functor between the descent data for the two
  vertical morphisms of a commutative square of schemes, given by base change.
* `AlgebraicGeometry.DescentData.pullbackFunctor`: this functor.

## References

* [Stacks Project, Tag 02VR](https://stacks.math.columbia.edu/tag/02VR)
* [Stacks Project, Tag 023Y](https://stacks.math.columbia.edu/tag/023Y)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.DescentData

open CategoryTheory Limits
open MorphismOfSchemeFamilies

/-- A functor from the descent data relative to `a : X ⟶ S` to those relative to `a' : X' ⟶ S'`, for
a commutative square with `f : X' ⟶ X`. It is base change along `f` on the schemes, the gluing
isomorphisms and the morphisms. -/
structure PullbackFunctor
    {S S' X X' : Scheme.{u}} (a : X ⟶ S) (a' : X' ⟶ S') (h : S' ⟶ S)
    (f : X' ⟶ X) (comm : f ≫ a = a' ≫ h) where
  /-- The functor on descent data. -/
  functor :
    DescentData (S := S) (X := fun _ : Unit ↦ X) (fun _ ↦ a) ⥤
      DescentData (S := S') (X := fun _ : Unit ↦ X') (fun _ ↦ a')
  /-- The scheme of the pullback is the base change along `f`. -/
  objIso (D : DescentData (S := S) (X := fun _ : Unit ↦ X) (fun _ ↦ a)) :
    (functor.obj D).obj () ≅ (Over.pullback f).obj (D.obj ())
  /-- The morphism between the sources of the gluing isomorphisms. -/
  sourceMap (D : DescentData (S := S) (X := fun _ : Unit ↦ X) (fun _ ↦ a)) :
    pullback (((functor.obj D).obj ()).hom ≫ a') a' ⟶
      pullback ((D.obj ()).hom ≫ a) a
  /-- The first component of `sourceMap`. -/
  sourceMap_fst (D : DescentData (S := S) (X := fun _ : Unit ↦ X) (fun _ ↦ a)) :
    sourceMap D ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (objIso D).hom.left ≫ pullback.fst _ _
  /-- The second component of `sourceMap`. -/
  sourceMap_snd (D : DescentData (S := S) (X := fun _ : Unit ↦ X) (fun _ ↦ a)) :
    sourceMap D ≫ pullback.snd _ _ = pullback.snd _ _ ≫ f
  /-- The morphism between the targets of the gluing isomorphisms. -/
  targetMap (D : DescentData (S := S) (X := fun _ : Unit ↦ X) (fun _ ↦ a)) :
    pullback a' (((functor.obj D).obj ()).hom ≫ a') ⟶
      pullback a ((D.obj ()).hom ≫ a)
  /-- The first component of `targetMap`. -/
  targetMap_fst (D : DescentData (S := S) (X := fun _ : Unit ↦ X) (fun _ ↦ a)) :
    targetMap D ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f
  /-- The second component of `targetMap`. -/
  targetMap_snd (D : DescentData (S := S) (X := fun _ : Unit ↦ X) (fun _ ↦ a)) :
    targetMap D ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (objIso D).hom.left ≫ pullback.fst _ _
  /-- The gluing isomorphism is the pullback of the given one. -/
  gluing (D : DescentData (S := S) (X := fun _ : Unit ↦ X) (fun _ ↦ a)) :
    ((functor.obj D).gluingPullbackIso () ()).hom ≫ targetMap D =
      sourceMap D ≫ (D.gluingPullbackIso () ()).hom
  /-- The functor is base change along `f` on morphisms. -/
  map {D E : DescentData (S := S) (X := fun _ : Unit ↦ X) (fun _ ↦ a)} (g : D ⟶ E) :
    (objIso D).hom ≫ (Over.pullback f).map (g.hom ()) =
      (functor.map g).hom () ≫ (objIso E).hom

/-- The commutative square as a morphism of families with one member. -/
private abbrev squareHom {S S' X X' : Scheme.{u}} (a : X ⟶ S) (a' : X' ⟶ S') (h : S' ⟶ S)
    (f : X' ⟶ X) (comm : f ≫ a = a' ≫ h) : MorphismOfSchemeFamilies.{u} where
  sourceBase := S'
  targetBase := S
  sourceFamily := { I₀ := ULift.{u} Unit, X := fun _ ↦ X', f := fun _ ↦ a' }
  targetFamily := { I₀ := ULift.{u} Unit, X := fun _ ↦ X, f := fun _ ↦ a }
  baseHom := h
  familyHom := { s₀ := fun _ ↦ ULift.up (), h₀ := fun _ ↦ f, w₀ := fun _ ↦ comm }

/-- Reindexing of descent data along a map of index sets. -/
private abbrev reindex {S X : Scheme.{u}} (a : X ⟶ S) {ι κ : Type*} (e : κ → ι) :
    DescentData (fun _ : ι ↦ a) ⥤ DescentData (fun _ : κ ↦ a) where
  obj D :=
    { obj := fun i ↦ D.obj (e i)
      gluing := fun i j ↦ D.gluing (e i) (e j)
      cocycle := fun i j k ↦ D.cocycle (e i) (e j) (e k) }
  map g :=
    { hom := fun i ↦ g.hom (e i)
      comm := fun i j ↦ g.comm (e i) (e j) }

/-- The pullback of descent data along a commutative square of schemes. -/
@[no_expose, stacks 02VR "the pullback functor on descent data"]
noncomputable def pullbackFunctor
    {S S' X X' : Scheme.{u}} (a : X ⟶ S) (a' : X' ⟶ S') (h : S' ⟶ S)
    (f : X' ⟶ X) (comm : f ≫ a = a' ≫ h) :
    PullbackFunctor a a' h f comm where
  functor := reindex a ULift.down ⋙
    (MorphismOfSchemeFamilies.pullbackFunctor (squareHom a a' h f comm)).functor ⋙
      reindex a' ULift.up
  objIso D := pulledBackDatumObjIso (squareHom a a' h f comm)
    ((reindex a ULift.down).obj D) (ULift.up ())
  sourceMap D := pulledBackDatumSourceMap (squareHom a a' h f comm)
    ((reindex a ULift.down).obj D) (ULift.up ()) (ULift.up ())
  sourceMap_fst _ := pullback.lift_fst _ _ _
  sourceMap_snd _ := pullback.lift_snd _ _ _
  targetMap D := pulledBackDatumTargetMap (squareHom a a' h f comm)
    ((reindex a ULift.down).obj D) (ULift.up ()) (ULift.up ())
  targetMap_fst _ := pullback.lift_fst _ _ _
  targetMap_snd _ := pullback.lift_snd _ _ _
  gluing D := pulledBackDatum_gluing (squareHom a a' h f comm)
    ((reindex a ULift.down).obj D) (ULift.up ()) (ULift.up ())
  map {D E} g := by
    let Q := MorphismOfSchemeFamilies.pullbackFunctor (squareHom a a' h f comm)
    have hQ := Q.map _ _ ((reindex a ULift.down).map g) (ULift.up ())
    have hid (D') : (eqToHom (Q.obj_eq D')).hom (ULift.up ()) = 𝟙 _ := rfl
    rw [hid, hid] at hQ
    exact (Category.id_comp _).symm.trans (hQ.trans (congrArg (_ ≫ ·) (Category.id_comp _)))

end AlgebraicGeometry.DescentData
