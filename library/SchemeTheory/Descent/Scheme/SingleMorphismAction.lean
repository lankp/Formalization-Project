/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Scheme/SingleMorphismAction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Scheme.SingleMorphism

/-!
# The action of points for a descent datum

Let `f : X ⟶ S` be a morphism of schemes and `V` a scheme over `X`. A morphism
`φ : V ×[S] X ⟶ X ×[S] V` lets a point `x : T ⟶ X` act on the points `v : T ⟶ V`.

## Main definitions

* `AlgebraicGeometry.gluingAction`: this action.
* `AlgebraicGeometry.DescentDatum.act`: the action for a descent datum.

## Main results

* `AlgebraicGeometry.cocycle_iff_gluingAction_act_act`: the cocycle condition is
  `(v · x) · y = v · y`.
* `AlgebraicGeometry.DescentDatum.act_self`: a point is fixed by its image in `X`.
* `AlgebraicGeometry.DescentDatum.hom_comm_iff`: a morphism over `X` is a morphism of descent data
  if and only if it is equivariant.

## References

* [Stacks Project, Tag 023V](https://stacks.math.columbia.edu/tag/023V)
* [Stacks Project, Tag 023W](https://stacks.math.columbia.edu/tag/023W)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.Limits

/-- The morphism with the three projections of a triple product as components is the identity. -/
lemma prodLift_triple_eq_id {C : Type*} [Category C] [HasBinaryProducts C] (A B D : C) :
    prod.lift (prod.lift ((prod.fst : (A ⨯ B) ⨯ D ⟶ A ⨯ B) ≫ prod.fst)
        ((prod.fst : (A ⨯ B) ⨯ D ⟶ A ⨯ B) ≫ prod.snd)) prod.snd = 𝟙 ((A ⨯ B) ⨯ D) := by
  refine prod.hom_ext ?_ ?_
  · refine prod.hom_ext ?_ ?_ <;> simp
  · simp

end CategoryTheory.Limits

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- The action of a point `x` of `X` on a point `v` of `V`: the component in `V` of `φ (v, x)`. -/
def gluingAction (V : Over X)
    (φ : (Over.map f).obj V ⨯ Over.mk f ⟶ Over.mk f ⨯ (Over.map f).obj V)
    {T : Over S} (v : T ⟶ (Over.map f).obj V) (x : T ⟶ Over.mk f) :
    T ⟶ (Over.map f).obj V :=
  prod.lift v x ≫ φ ≫ prod.snd

variable (V : Over X)
  (φ : (Over.map f).obj V ⨯ Over.mk f ⟶ Over.mk f ⨯ (Over.map f).obj V)

/-- The action is natural in `T`. -/
@[simp]
lemma comp_gluingAction {T U : Over S} (k : U ⟶ T)
    (v : T ⟶ (Over.map f).obj V) (x : T ⟶ Over.mk f) :
    k ≫ gluingAction V φ v x = gluingAction V φ (k ≫ v) (k ≫ x) := by
  simp only [gluingAction, ← Category.assoc, prod.comp_lift]

/-- The point `v · x` lies over `x`. -/
lemma gluingAction_comp_structureMap
    (h2 : φ ≫ prod.snd ≫ structureMap f V = prod.snd)
    {T : Over S} (v : T ⟶ (Over.map f).obj V) (x : T ⟶ Over.mk f) :
    gluingAction V φ v x ≫ structureMap f V = x := by
  simp only [gluingAction, Category.assoc]
  rw [h2, prod.lift_snd]

section Cocycle

variable {T : Over S} (v : T ⟶ (Over.map f).obj V) (x y : T ⟶ Over.mk f)

/-- The component in `V` of the left side of the cocycle condition at `(v, x, y)` is
`(v · x) · y`. -/
lemma gluingAction_cocycleLhs_snd :
    prod.lift (prod.lift v x) y ≫ prod.map φ (𝟙 (Over.mk f)) ≫ prodMapLastTwo φ ≫ prod.snd =
      gluingAction V φ (gluingAction V φ v x) y := by
  simp only [prodMapLastTwo, prod.associator_hom, prod.associator_inv]
  simp [gluingAction, prod.comp_lift, prod.comp_lift_assoc, ← prod.lift_fst_comp_snd_comp]

/-- The component in `V` of the right side of the cocycle condition at `(v, x, y)` is `v · y`. -/
lemma gluingAction_cocycleRhs_snd :
    prod.lift (prod.lift v x) y ≫ prodMapFirstThird φ ≫ prod.snd = gluingAction V φ v y := by
  simp only [prodMapFirstThird, prodMapLastTwo, prod.associator_hom, prod.associator_inv,
    prod.braiding_hom]
  simp [gluingAction, prod.comp_lift, prod.comp_lift_assoc, ← prod.lift_fst_comp_snd_comp]

/-- The component in `X ×[S] X` of the left side of the cocycle condition at `(v, x, y)`. -/
lemma gluingAction_cocycleLhs_fst (h1 : φ ≫ prod.fst = prod.fst ≫ structureMap f V)
    (h2 : φ ≫ prod.snd ≫ structureMap f V = prod.snd) :
    prod.lift (prod.lift v x) y ≫ prod.map φ (𝟙 (Over.mk f)) ≫ prodMapLastTwo φ ≫ prod.fst =
      prod.lift (v ≫ structureMap f V) x := by
  simp only [prodMapLastTwo, prod.associator_hom, prod.associator_inv]
  apply prod.hom_ext
  · simp [prod.comp_lift, ← prod.lift_fst_comp_snd_comp, h1]
  · simp [prod.comp_lift, ← prod.lift_fst_comp_snd_comp, h1, h2]

/-- The component in `X ×[S] X` of the right side of the cocycle condition at `(v, x, y)`. -/
lemma gluingAction_cocycleRhs_fst (h1 : φ ≫ prod.fst = prod.fst ≫ structureMap f V) :
    prod.lift (prod.lift v x) y ≫ prodMapFirstThird φ ≫ prod.fst =
      prod.lift (v ≫ structureMap f V) x := by
  simp only [prodMapFirstThird, prodMapLastTwo, prod.associator_hom, prod.associator_inv,
    prod.braiding_hom]
  apply prod.hom_ext
  · simp [prod.comp_lift, ← prod.lift_fst_comp_snd_comp, h1]
  · simp [prod.comp_lift, ← prod.lift_fst_comp_snd_comp]

end Cocycle

/-- Let `φ : V ×[S] X ⟶ X ×[S] V` lie over `X ×[S] X`. It satisfies the cocycle condition if and
only if `(v · x) · y = v · y` for all points. -/
lemma cocycle_iff_gluingAction_act_act
    (h1 : φ ≫ prod.fst = prod.fst ≫ structureMap f V)
    (h2 : φ ≫ prod.snd ≫ structureMap f V = prod.snd) :
    prod.map φ (𝟙 (Over.mk f)) ≫ prodMapLastTwo φ = prodMapFirstThird φ ↔
      ∀ {T : Over S} (v : T ⟶ (Over.map f).obj V) (x y : T ⟶ Over.mk f),
        gluingAction V φ (gluingAction V φ v x) y = gluingAction V φ v y := by
  constructor
  · intro hc T v x y
    have h := congrArg (fun t ↦ prod.lift (prod.lift v x) y ≫ t ≫
      (prod.snd : _ ⟶ (Over.map f).obj V)) hc
    simp only [prodMapLastTwo, prodMapFirstThird, prod.associator_hom, prod.associator_inv,
      prod.braiding_hom] at h
    simpa [gluingAction, prod.comp_lift, prod.comp_lift_assoc,
      ← prod.lift_fst_comp_snd_comp] using h
  · intro ha
    rw [← Category.id_comp (prod.map φ (𝟙 (Over.mk f)) ≫ prodMapLastTwo φ),
      ← Category.id_comp (prodMapFirstThird φ), ← prodLift_triple_eq_id]
    refine prod.hom_ext ?_ ?_
    · simpa only [Category.assoc] using (gluingAction_cocycleLhs_fst V φ _ _ _ h1 h2).trans
        (gluingAction_cocycleRhs_fst V φ _ _ _ h1).symm
    · simpa only [Category.assoc, ha] using (gluingAction_cocycleLhs_snd V φ _ _ _).trans
        ((ha _ _ _).trans (gluingAction_cocycleRhs_snd V φ _ _ _).symm)

namespace DescentDatum

/-- The action of the points of `X` on the points of the scheme of a descent datum. -/
def act (D : DescentDatum f) {T : Over S} (v : T ⟶ (Over.map f).obj D.over)
    (x : T ⟶ Over.mk f) : T ⟶ (Over.map f).obj D.over :=
  gluingAction D.over D.transition.hom.left v x

variable (D : DescentDatum f)

/-- The gluing isomorphism is compatible with the first projections to `X`. -/
lemma transition_hom_left_comp_fst :
    D.transition.hom.left ≫ prod.fst = prod.fst ≫ structureMap f D.over :=
  D.gluing_hom_fst () ()

/-- The gluing isomorphism is compatible with the second projections to `X`. -/
lemma transition_hom_left_comp_snd_structureMap :
    D.transition.hom.left ≫ prod.snd ≫ structureMap f D.over = prod.snd :=
  D.gluing_hom_snd_structureMap () ()

/-- The action is natural in `T`. -/
@[simp]
lemma comp_act {T U : Over S} (k : U ⟶ T) (v : T ⟶ (Over.map f).obj D.over)
    (x : T ⟶ Over.mk f) : k ≫ D.act v x = D.act (k ≫ v) (k ≫ x) :=
  comp_gluingAction D.over D.transition.hom.left k v x

/-- The point `v · x` lies over `x`. -/
@[simp]
lemma act_comp_structureMap {T : Over S} (v : T ⟶ (Over.map f).obj D.over)
    (x : T ⟶ Over.mk f) : D.act v x ≫ structureMap f D.over = x :=
  gluingAction_comp_structureMap D.over D.transition.hom.left
    D.transition_hom_left_comp_snd_structureMap v x

/-- For a descent datum, `(v · x) · y = v · y`. -/
lemma act_act {T : Over S} (v : T ⟶ (Over.map f).obj D.over) (x y : T ⟶ Over.mk f) :
    D.act (D.act v x) y = D.act v y :=
  (cocycle_iff_gluingAction_act_act D.over D.transition.hom.left
    D.transition_hom_left_comp_fst D.transition_hom_left_comp_snd_structureMap).mp
    D.cocycle_triangle v x y

/-- A point of `V` is fixed by its image in `X`. -/
lemma act_self {T : Over S} (v : T ⟶ (Over.map f).obj D.over) :
    D.act v (v ≫ structureMap f D.over) = v := by
  have hdiag : D.act (𝟙 ((Over.map f).obj D.over)) (structureMap f D.over) =
      𝟙 ((Over.map f).obj D.over) := D.diagHom_eq_id
  calc D.act v (v ≫ structureMap f D.over)
      = v ≫ D.act (𝟙 ((Over.map f).obj D.over)) (structureMap f D.over) := by
        rw [comp_act, Category.comp_id]
    _ = v := by rw [hdiag, Category.comp_id]

/-- A morphism of schemes over `X` is compatible with two gluing isomorphisms if and only if it is
equivariant for the actions. -/
lemma hom_comm_iff (D E : DescentDatum f) (h : D.over ⟶ E.over) :
    prod.map ((Over.map f).map h) (𝟙 (Over.mk f)) ≫ E.transition.hom.left =
        D.transition.hom.left ≫ prod.map (𝟙 (Over.mk f)) ((Over.map f).map h) ↔
      ∀ {T : Over S} (v : T ⟶ (Over.map f).obj D.over) (x : T ⟶ Over.mk f),
        D.act v x ≫ (Over.map f).map h = E.act (v ≫ (Over.map f).map h) x := by
  have hmap : (Over.map f).map h ≫ structureMap f E.over = structureMap f D.over :=
    Over.OverMorphism.ext (Over.w h)
  have key1 : ∀ {T : Over S} (v : T ⟶ (Over.map f).obj D.over) (x : T ⟶ Over.mk f),
      prod.lift v x ≫ (prod.map ((Over.map f).map h) (𝟙 (Over.mk f)) ≫
          E.transition.hom.left) ≫ prod.snd = E.act (v ≫ (Over.map f).map h) x := by
    intro T v x
    simp only [act, gluingAction, Category.assoc, ← Category.assoc (prod.lift v x),
      prod.lift_map, Category.comp_id]
  have key2 : ∀ {T : Over S} (v : T ⟶ (Over.map f).obj D.over) (x : T ⟶ Over.mk f),
      prod.lift v x ≫ (D.transition.hom.left ≫
          prod.map (𝟙 (Over.mk f)) ((Over.map f).map h)) ≫ prod.snd =
        D.act v x ≫ (Over.map f).map h := by
    intro T v x
    simp only [act, gluingAction, Category.assoc, prod.map_snd]
  constructor
  · intro hc T v x
    rw [← key1, ← key2, hc]
  · intro ha
    have hu := prod.lift_fst_snd (X := (Over.map f).obj D.over) (Y := Over.mk f)
    have hL := key1 (prod.fst : (Over.map f).obj D.over ⨯ Over.mk f ⟶ _) prod.snd
    have hR := key2 (prod.fst : (Over.map f).obj D.over ⨯ Over.mk f ⟶ _) prod.snd
    rw [hu, Category.id_comp] at hL hR
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, E.transition_hom_left_comp_fst, prod.map_fst_assoc, hmap,
        Category.assoc, prod.map_fst, Category.comp_id, D.transition_hom_left_comp_fst]
    · rw [hL, hR, ha]

end DescentDatum

end AlgebraicGeometry
