/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/GroupoidRestriction/Restrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidRestriction.Composition

/-!
# The restriction of a groupoid in algebraic spaces

Let `(U, R, s, t, c)` be a groupoid in algebraic spaces over `B` and `g : U' ⟶ U` a morphism.  The
restriction has the objects `U'` and the arrows `U' ×_{g, U, t} R ×_{s, U, g} U'`
([Stacks, Tag 044C]).

## Main definitions

* `AlgebraicGeometry.GroupoidInAlgebraicSpaces.Restriction`: a groupoid with these objects and
  arrows and a morphism to the given one, fully faithful on sections.
* `AlgebraicGeometry.GroupoidInAlgebraicSpaces.restrictedGroupoid`,
  `AlgebraicGeometry.GroupoidInAlgebraicSpaces.restrictedGroupoidHom`: the groupoid and the
  morphism.
* `AlgebraicGeometry.GroupoidInAlgebraicSpaces.restrict`: the restriction.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 044C, 04RN
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace GroupoidInAlgebraicSpaces

/-- A restriction of a groupoid in algebraic spaces along `g : U' ⟶ U`: a groupoid with objects `U'`
and arrows `U' ×_{g, U, t} R ×_{s, U, g} U'`, and a morphism to the given one that is `g` on
objects, the middle projection on arrows, and fully faithful on the sections over every scheme of
the site. -/
structure Restriction
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects) where
  /-- The restricted groupoid. -/
  groupoid : GroupoidInAlgebraicSpaces C S hS B
  /-- Its space of objects is `U'`. -/
  objects_eq : groupoid.objects = U'
  /-- Its space of arrows is the iterated fibre product. -/
  arrows_eq : groupoid.arrows = restrictionArrows G g
  /-- The structure morphism of the objects is that of `U` after `g`. -/
  objectsToBase_eq : groupoid.objectsToBase =
    eqToHom objects_eq ≫ g ≫ G.objectsToBase
  /-- The structure morphism of the arrows is that of `R` after the projection. -/
  arrowsToBase_eq : groupoid.arrowsToBase =
    eqToHom arrows_eq ≫ restrictionArrowsToArrows G g ≫ G.arrowsToBase
  /-- The source is the last projection. -/
  source_eq : groupoid.source =
    eqToHom arrows_eq ≫ restrictionSource G g ≫ eqToHom objects_eq.symm
  /-- The target is the first projection. -/
  target_eq : groupoid.target =
    eqToHom arrows_eq ≫ restrictionTarget G g ≫ eqToHom objects_eq.symm
  /-- The morphism from the restricted groupoid to `G`. -/
  hom : GroupoidInAlgebraicSpaces.Hom groupoid G
  /-- On objects the morphism is `g`. -/
  mapObjects_eq : hom.toGroupoidHom.mapObjects = (eqToHom objects_eq ≫ g).hom
  /-- On arrows the morphism is the middle projection. -/
  mapArrows_eq : hom.toGroupoidHom.mapArrows =
    (eqToHom arrows_eq ≫ restrictionArrowsToArrows G g).hom
  /-- On the sections over every `T` the morphism is fully faithful. -/
  evaluation_fullyFaithful :
    ∀ T : (BigFppfOver C S hS)ᵒᵖ,
      Nonempty (hom.toGroupoidHom.evaluation T).FullyFaithful

/-! ### Sections of the restricted arrows -/

section

variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S} {B : AlgebraicSpaces C S hS}
  (G : GroupoidInAlgebraicSpaces C S hS B) {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects)
  {T : (BigFppfOver C S hS)ᵒᵖ}

/-- A section of the restricted arrows is determined by its source, its target and its arrow. -/
private theorem restrictionArrows_ext {z w : (restrictionArrows G g).obj.obj T}
    (hs : (restrictionSource G g).hom.app T z = (restrictionSource G g).hom.app T w)
    (ha : (restrictionArrowsToArrows G g).hom.app T z = (restrictionArrowsToArrows G g).hom.app T w)
    (ht : (restrictionTarget G g).hom.app T z = (restrictionTarget G g).hom.app T w) : z = w := by
  apply (restrictionArrowDataEquiv G g T).injective
  apply RestrictionArrowData.ext
  · rwa [restrictionArrowDataEquiv_source, restrictionArrowDataEquiv_source]
  · rwa [restrictionArrowDataEquiv_arrow, restrictionArrowDataEquiv_arrow]
  · rwa [restrictionArrowDataEquiv_target, restrictionArrowDataEquiv_target]

/-- The arrow of the section that corresponds to a morphism between images under `g`. -/
private theorem arrow_restrictionHomEquiv {x y : U'.obj.obj T}
    (f : @Quiver.Hom (G.toGroupoidInFunctors.Evaluation T) _ (g.hom.app T x) (g.hom.app T y)) :
    (restrictionArrowsToArrows G g).hom.app T (restrictionHomEquiv G g T x y f).1 =
      (G.toGroupoidInFunctors.evaluationArrowEquiv T _ _ f).1 := by
  rw [← restrictionArrowDataEquiv_arrow]
  exact congrArg RestrictionArrowData.arrow (Equiv.apply_symm_apply _ _)

private theorem source_restrictionArrowsToArrows (z : (restrictionArrows G g).obj.obj T) :
    G.source.hom.app T ((restrictionArrowsToArrows G g).hom.app T z) =
      g.hom.app T ((restrictionSource G g).hom.app T z) :=
  congrArg (fun k ↦ k.hom.app T z) (restriction_condition G g).symm

private theorem target_restrictionArrowsToArrows (z : (restrictionArrows G g).obj.obj T) :
    G.target.hom.app T ((restrictionArrowsToArrows G g).hom.app T z) =
      g.hom.app T ((restrictionTarget G g).hom.app T z) :=
  congrArg (fun k ↦ k.hom.app T z) (restriction_condition' G g)

/-- The composite of two composable sections of the restricted arrows. -/
private noncomputable abbrev compSection (a b : (restrictionArrows G g).obj.obj T)
    (h : (restrictionSource G g).hom.app T a = (restrictionTarget G g).hom.app T b) :
    (restrictionArrows G g).obj.obj T :=
  (composableToPullback (restrictionSource G g).hom (restrictionTarget G g).hom ≫
    (restrictionComp G g).hom).app T ⟨(a, b), h⟩

variable (a b : (restrictionArrows G g).obj.obj T)
  (h : (restrictionSource G g).hom.app T a = (restrictionTarget G g).hom.app T b)

private theorem source_compSection :
    (restrictionSource G g).hom.app T (compSection G g a b h) =
      (restrictionSource G g).hom.app T b :=
  (restrictionCompositionData_hom_source_app G g T _).trans
    (congrArg _ (composableToPullback_app_snd _ _ T _))

private theorem target_compSection :
    (restrictionTarget G g).hom.app T (compSection G g a b h) =
      (restrictionTarget G g).hom.app T a :=
  (restrictionCompositionData_hom_target_app G g T _).trans
    (congrArg _ (composableToPullback_app_fst _ _ T _))

private theorem arrow_compSection
    (hG : G.source.hom.app T ((restrictionArrowsToArrows G g).hom.app T a) =
      G.target.hom.app T ((restrictionArrowsToArrows G g).hom.app T b)) :
    (restrictionArrowsToArrows G g).hom.app T (compSection G g a b h) =
      G.toGroupoidInFunctors.compose T ((restrictionArrowsToArrows G g).hom.app T a)
        ((restrictionArrowsToArrows G g).hom.app T b) hG :=
  ((restrictionCompositionData_hom_arrow_app G g T _).trans
    (restrictionCompositionData_underlying_comp_app G g T _)).trans
    (congrArg (G.toGroupoidInFunctors.comp.app T) (Subtype.ext (Prod.ext
      (congrArg ((restrictionArrowsToArrows G g).hom.app T)
        (composableToPullback_app_fst _ _ T ⟨(a, b), h⟩))
      (congrArg ((restrictionArrowsToArrows G g).hom.app T)
        (composableToPullback_app_snd _ _ T ⟨(a, b), h⟩)))))

end

/-! ### The restriction -/

section

variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S} {B : AlgebraicSpaces C S hS}
  (G : GroupoidInAlgebraicSpaces C S hS B) {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects)

/-- The composition of the restricted arrows is a morphism over the base. -/
private theorem restrictionComp_over :
    restrictionComp G g ≫ restrictionArrowsToArrows G g ≫ G.arrowsToBase =
      fiberProductFst (restrictionSource G g) (restrictionTarget G g) ≫
        restrictionArrowsToArrows G g ≫ G.arrowsToBase := by
  have h : restrictionArrowsToArrows G g ≫ G.arrowsToBase =
      restrictionTarget G g ≫ g ≫ G.objectsToBase := by
    rw [← G.target_over, ← Category.assoc, restriction_condition', Category.assoc]
  rw [h, ← Category.assoc, ← Category.assoc _ (restrictionTarget G g)]
  exact congrArg (· ≫ g ≫ G.objectsToBase) (restrictionCompositionData G g).hom_target

/-- The restricted arrows over `T` are the arrows of the groupoid induced on `U'(T)` by `g`. -/
private theorem nonempty_pointwiseGroupoid_restriction (T : (BigFppfOver C S hS)ᵒᵖ) :
    Nonempty (Deformation.PointwiseGroupoid ((restrictionSource G g).hom.app T)
      ((restrictionTarget G g).hom.app T) fun p ↦
        (composableToPullback (restrictionSource G g).hom (restrictionTarget G g).hom ≫
          (restrictionComp G g).hom).app T p) := by
  let _ : Groupoid (G.objects.obj.obj T) := G.toGroupoidInFunctors.evaluationGroupoid T
  let F : U'.obj.obj T → G.objects.obj.obj T := g.hom.app T
  let _ : Groupoid (U'.obj.obj T) := InducedCategory.groupoid _ F
  refine ⟨{
    groupoid := inferInstance
    arrowEquiv x y := (InducedCategory.homEquiv (F := F)).trans (restrictionHomEquiv G g T x y)
    comp_eq {x y z} f k := ?_ }⟩
  let f' : F x ⟶ F y := InducedCategory.homEquiv (F := F) f
  let k' : F y ⟶ F z := InducedCategory.homEquiv (F := F) k
  let a := restrictionHomEquiv G g T y z k'
  let b := restrictionHomEquiv G g T x y f'
  let c := restrictionHomEquiv G g T x z (f' ≫ k')
  have hab := a.2.1.trans b.2.2.symm
  change c.1 = compSection G g a.1 b.1 hab
  refine restrictionArrows_ext G g ?_ ?_ ?_
  · exact c.2.1.trans ((source_compSection G g _ _ hab).trans b.2.1).symm
  · have hG := (source_restrictionArrowsToArrows G g a.1).trans
      ((congrArg F hab).trans (target_restrictionArrowsToArrows G g b.1).symm)
    refine (arrow_restrictionHomEquiv G g _).trans (.trans ?_
      (arrow_compSection G g _ _ hab hG).symm)
    refine (G.toGroupoidInFunctors.evaluationArrowEquiv_comp T f' k').trans ?_
    exact congrArg (G.toGroupoidInFunctors.comp.app T) (Subtype.ext (Prod.ext
      (arrow_restrictionHomEquiv G g k').symm (arrow_restrictionHomEquiv G g f').symm))
  · exact c.2.2.trans ((target_compSection G g _ _ hab).trans a.2.2).symm

/-- The restriction of a groupoid in algebraic spaces along `g : U' ⟶ U`, as a groupoid. -/
noncomputable def restrictedGroupoid : GroupoidInAlgebraicSpaces C S hS B where
  objects := U'
  arrows := restrictionArrows G g
  objectsToBase := g ≫ G.objectsToBase
  arrowsToBase := restrictionArrowsToArrows G g ≫ G.arrowsToBase
  source := restrictionSource G g
  target := restrictionTarget G g
  source_over := by rw [← Category.assoc, restriction_condition, Category.assoc, G.source_over]
  target_over := by rw [← Category.assoc, ← restriction_condition', Category.assoc, G.target_over]
  comp := restrictionComp G g
  comp_over := by exact restrictionComp_over G g
  pointwiseGroupoid := by exact nonempty_pointwiseGroupoid_restriction G g

/-- An arrow with source and target `x` that is its own square is the identity of `x`. -/
private theorem eq_identity_of_compose_self {D : Type*} [Category* D]
    (K : Deformation.GroupoidInFunctors D) {T : D} {x : K.Evaluation T} {a : K.arrows.obj T}
    (hs : K.source.app T a = x) (ht : K.target.app T a = x)
    (h : K.compose T a a (hs.trans ht.symm) = a) : a = K.identity T x := by
  let f : x ⟶ x := (K.evaluationArrowEquiv T x x).symm ⟨a, hs, ht⟩
  have hf : (K.evaluationArrowEquiv T x x f).1 = a := congrArg Subtype.val
    (Equiv.apply_symm_apply _ _)
  have hff : f ≫ f = f := by
    refine (K.evaluationArrowEquiv T x x).injective (Subtype.ext ?_)
    rw [K.evaluationArrowEquiv_comp]
    simp only [hf, h]
  rw [← hf, eq_id_of_idempotent_isIso f hff, K.evaluationArrowEquiv_id]

private theorem compose_identity_self {D : Type*} [Category* D]
    (K : Deformation.GroupoidInFunctors D) {T : D} (x : K.Evaluation T) :
    K.compose T (K.identity T x) (K.identity T x)
      ((K.evaluationArrowEquiv T x x (𝟙 x)).2.1.trans
        (K.evaluationArrowEquiv T x x (𝟙 x)).2.2.symm) = K.identity T x := by
  have h := K.evaluationArrowEquiv_comp T (𝟙 x) (𝟙 x)
  rw [Category.id_comp] at h
  exact h.symm

/-- The morphism from the restriction of a groupoid to the groupoid. -/
noncomputable def restrictedGroupoidHom : Hom (restrictedGroupoid G g) G where
  toGroupoidHom :=
    { mapObjects := g.hom
      mapArrows := (restrictionArrowsToArrows G g).hom
      map_source _ z := by exact source_restrictionArrowsToArrows G g z
      map_target _ z := by exact target_restrictionArrowsToArrows G g z
      map_id T x := by
        have h := ((restrictedGroupoid G g).toGroupoidInFunctors.evaluationArrowEquiv T x x (𝟙 x)).2
        refine eq_identity_of_compose_self G.toGroupoidInFunctors
          ((source_restrictionArrowsToArrows G g _).trans (congrArg _ h.1))
          ((target_restrictionArrowsToArrows G g _).trans (congrArg _ h.2)) ?_
        exact (arrow_compSection G g _ _ (h.1.trans h.2.symm) _).symm.trans
          (congrArg _ (compose_identity_self (restrictedGroupoid G g).toGroupoidInFunctors x))
      map_comp _ a b h := by exact (arrow_compSection G g a b h _).symm }
  mapObjects_over := rfl
  mapArrows_over := rfl

private theorem nonempty_fullyFaithful_restrictedGroupoidHom (T : (BigFppfOver C S hS)ᵒᵖ) :
    Nonempty ((restrictedGroupoidHom G g).toGroupoidHom.evaluation T).FullyFaithful := by
  let F := (restrictedGroupoidHom G g).toGroupoidHom
  let q := (restrictedGroupoid G g).toGroupoidInFunctors.evaluationArrowEquiv T
  have : (F.evaluation T).Full := ⟨fun {x y} f ↦ by
    let z := restrictionHomEquiv G g T x y f
    refine ⟨(q x y).symm z, (G.toGroupoidInFunctors.evaluationArrowEquiv T _ _).injective
      (Subtype.ext ((F.evaluation_map_arrow T _).trans ?_))⟩
    refine (congrArg (fun w ↦ F.mapArrows.app T w.1) ((q x y).apply_symm_apply z)).trans ?_
    exact arrow_restrictionHomEquiv G g f⟩
  have : (F.evaluation T).Faithful := ⟨fun {x y} f k hfk ↦ by
    refine (q x y).injective (Subtype.ext (restrictionArrows_ext G g ?_ ?_ ?_))
    · exact (q x y f).2.1.trans (q x y k).2.1.symm
    · exact (F.evaluation_map_arrow T f).symm.trans
        ((congrArg (fun l ↦ (G.toGroupoidInFunctors.evaluationArrowEquiv T _ _ l).1) hfk).trans
          (F.evaluation_map_arrow T k))
    · exact (q x y f).2.2.trans (q x y k).2.2.symm⟩
  exact ⟨.ofFullyFaithful (F.evaluation T)⟩

/-- **Stacks 044C.** The restriction of a groupoid in algebraic spaces along a morphism to its space
of objects. -/
@[stacks 044C "the restriction of the groupoid to U'",
  stacks 04RN "the fibre-product diagram defining R' with its source and target maps"]
noncomputable def restrict : Restriction G g where
  groupoid := restrictedGroupoid G g
  objects_eq := rfl
  arrows_eq := rfl
  objectsToBase_eq := (Category.id_comp _).symm
  arrowsToBase_eq := (Category.id_comp _).symm
  source_eq := ((Category.id_comp _).trans (Category.comp_id _)).symm
  target_eq := ((Category.id_comp _).trans (Category.comp_id _)).symm
  hom := restrictedGroupoidHom G g
  mapObjects_eq := congrArg (·.hom) (Category.id_comp g).symm
  mapArrows_eq := congrArg (·.hom) (Category.id_comp (restrictionArrowsToArrows G g)).symm
  evaluation_fullyFaithful := by exact nonempty_fullyFaithful_restrictedGroupoidHom G g

end

end GroupoidInAlgebraicSpaces

end AlgebraicGeometry

end
