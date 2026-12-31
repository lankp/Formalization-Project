/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Scheme/PullbackFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.Scheme.PulledBackDatum

/-!
# The pullback functor on descent data for a morphism of families

## Main definitions

* `AlgebraicGeometry.MorphismOfSchemeFamilies.PullbackFunctor`: a functor on descent data with the
  values of the pullback on objects and morphisms.
* `AlgebraicGeometry.MorphismOfSchemeFamilies.pullbackFunctor`: this functor.

## References

* [Stacks Project, Tag 02VS](https://stacks.math.columbia.edu/tag/02VS)
* [Stacks Project, Tag 02VT](https://stacks.math.columbia.edu/tag/02VT)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.MorphismOfSchemeFamilies

variable (F : MorphismOfSchemeFamilies.{u})

private lemma pulledBackDatum_obj_hom (D : DescentData F.targetFamily.f) (i : F.sourceFamily.I₀) :
    ((pulledBackDatum F D).obj i).hom =
      (pulledBackDatumObjIso F D i).hom.left ≫
        pullback.snd (D.obj (F.familyHom.s₀ i)).hom (F.familyHom.h₀ i) := by
  simpa only [Over.pullback_obj_hom] using (Over.w (pulledBackDatumObjIso F D i).hom).symm

/-- The base changes of the components of a morphism of descent data. -/
def pulledBackHom {D E : DescentData F.targetFamily.f} (φ : D ⟶ E)
    (i : F.sourceFamily.I₀) : (pulledBackDatum F D).obj i ⟶ (pulledBackDatum F E).obj i :=
  (pulledBackDatumObjIso F D i).hom ≫
    (Over.pullback (F.familyHom.h₀ i)).map (φ.hom (F.familyHom.s₀ i)) ≫
      (pulledBackDatumObjIso F E i).inv

private lemma pulledBackHom_left_fst {D E : DescentData F.targetFamily.f} (φ : D ⟶ E)
    (i : F.sourceFamily.I₀) :
    (pulledBackHom F φ i).left ≫ (pulledBackDatumObjIso F E i).hom.left ≫
        pullback.fst (E.obj (F.familyHom.s₀ i)).hom (F.familyHom.h₀ i) =
      (pulledBackDatumObjIso F D i).hom.left ≫
        pullback.fst (D.obj (F.familyHom.s₀ i)).hom (F.familyHom.h₀ i) ≫
          (φ.hom (F.familyHom.s₀ i)).left := by
  have h : pulledBackHom F φ i ≫ (pulledBackDatumObjIso F E i).hom =
      (pulledBackDatumObjIso F D i).hom ≫
        (Over.pullback (F.familyHom.h₀ i)).map (φ.hom (F.familyHom.s₀ i)) := by
    simp [pulledBackHom]
  have h' := congrArg Over.Hom.left h
  simp only [Over.comp_left] at h'
  rw [reassoc_of% h']
  exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)

/-- The base changes of the components are compatible with the gluing isomorphisms. -/
private lemma pulledBackHom_comm {D E : DescentData F.targetFamily.f} (φ : D ⟶ E)
    (i j : F.sourceFamily.I₀) :
    DescentData.sourceMap (pulledBackHom F φ i) (F.sourceFamily.f j) ≫
        ((pulledBackDatum F E).gluingPullbackIso i j).hom ≫ pullback.snd _ _ =
      ((pulledBackDatum F D).gluingPullbackIso i j).hom ≫ pullback.snd _ _ ≫
        (pulledBackHom F φ j).left := by
  have hS : DescentData.sourceMap (pulledBackHom F φ i) (F.sourceFamily.f j) ≫
      pulledBackDatumSourceMap F E i j = pulledBackDatumSourceMap F D i j ≫
        DescentData.sourceMap (φ.hom (F.familyHom.s₀ i))
          (F.targetFamily.f (F.familyHom.s₀ j)) := by
    apply pullback.hom_ext
    · simpa [DescentData.sourceMap, pulledBackDatumSourceMap] using
        congrArg (pullback.fst _ _ ≫ ·) (pulledBackHom_left_fst F φ i)
    · simp [DescentData.sourceMap, pulledBackDatumSourceMap]
  have hE := congrArg (· ≫ pullback.snd _ _) (pulledBackDatum_gluing F E i j)
  have hD := congrArg (· ≫ pullback.snd _ _) (pulledBackDatum_gluing F D i j)
  simp only [pulledBackDatumTargetMap, Category.assoc, pullback.lift_snd] at hE hD
  apply (cancel_mono (pulledBackDatumObjIso F E j).hom.left).mp
  apply pullback.hom_ext
  · simp only [Category.assoc, hE, reassoc_of% hS, pulledBackHom_left_fst]
    rw [DescentData.comm_iff.mp (φ.comm _ _)]
    exact ((reassoc_of% hD) _).symm
  · simp only [Category.assoc, ← pulledBackDatum_obj_hom, Over.w, gluingPullback_snd]
    exact pullback.lift_snd _ _ _

/-- A functor between the categories of descent data that sends a datum to its pullback and a
morphism to its base changes. -/
structure PullbackFunctor where
  /-- The functor on descent data. -/
  functor : DescentData F.targetFamily.f ⥤ DescentData F.sourceFamily.f
  /-- Its value on an object is the pullback. -/
  obj_eq (D : DescentData F.targetFamily.f) :
    functor.obj D = pulledBackDatum F D
  /-- Its value on a morphism is given by the base changes of the components. -/
  map (D E : DescentData F.targetFamily.f) (φ : D ⟶ E)
      (i : F.sourceFamily.I₀) :
    (eqToHom (obj_eq D)).hom i ≫
        (pulledBackDatumObjIso F D i).hom ≫
        (Over.pullback (F.familyHom.h₀ i)).map (φ.hom (F.familyHom.s₀ i)) =
      (functor.map φ).hom i ≫
        (eqToHom (obj_eq E)).hom i ≫
        (pulledBackDatumObjIso F E i).hom

/-- The pullback of descent data along a morphism of families, as a functor. -/
@[stacks 02VS "pullback_functor"]
noncomputable def pullbackFunctor : PullbackFunctor F where
  functor :=
    { obj := pulledBackDatum F
      map φ := ⟨pulledBackHom F φ, fun i j ↦
        by exact DescentData.comm_iff.mpr (pulledBackHom_comm F φ i j)⟩
      map_id D := DescentData.hom_ext fun i ↦ by simp [pulledBackHom]
      map_comp φ ψ := DescentData.hom_ext fun i ↦ by simp [pulledBackHom] }
  obj_eq _ := rfl
  map D E φ i := by simp [pulledBackHom]

end AlgebraicGeometry.MorphismOfSchemeFamilies

add_to_stacks 02VT AlgebraicGeometry.MorphismOfSchemeFamilies.pullbackFunctor
