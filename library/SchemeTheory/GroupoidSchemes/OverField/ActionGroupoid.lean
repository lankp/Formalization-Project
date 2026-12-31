/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/ActionGroupoid.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.ActionGroupoid
public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.GroupoidSchemes.Basic

/-!
# The groupoid scheme associated to a group scheme action

An action of a group scheme `G` over `Y` on a scheme `X` over `Y` gives a groupoid scheme, with
objects `X` and arrows `G ⊗ X`.

## Main definitions

* `AlgebraicGeometry.actionGroupoidScheme` is the groupoid scheme of an action over any base of `Y`,
  with composition `AlgebraicGeometry.actionComposition` and inverse
  `AlgebraicGeometry.actionInverse`.
* `AlgebraicGeometry.ActionGroupoidConstruction` records the resulting groupoid scheme together
  with the specified formulas for all its structure morphisms.

## Main results

* `AlgebraicGeometry.groupoidSchemeOfAction` constructs the action groupoid scheme over any
  base of `Y`.

## References

* [Stacks Project, Tag 0234](https://stacks.math.columbia.edu/tag/0234)
* [Stacks Project, Tag 0444](https://stacks.math.columbia.edu/tag/0444)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry

universe u

variable {S : Scheme.{u}} (Y : Over S) (G X : Over Y.left) [GrpObj G] [ModObj G X]

/-- Regarding schemes over `Y` as schemes over a base of `Y` preserves fibre products. -/
theorem overMap_preserves_pullback (A B C : Over Y.left) (f : A ⟶ C) (g : B ⟶ C) :
    IsPullback
      ((Over.map Y.hom).map (pullback.fst f g))
      ((Over.map Y.hom).map (pullback.snd f g))
      ((Over.map Y.hom).map f) ((Over.map Y.hom).map g) := by
  refine IsPullback.of_map (Over.forget S) ?_ ((IsPullback.of_hasPullback f g).map (Over.forget _))
  rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition]

/-- The inverse map of the action groupoid over `Y`: it sends `(g,x)` to
`(g⁻¹,g • x)`. -/
noncomputable def actionInverse : G ⊗ X ⟶ G ⊗ X :=
  DCAG.Groupoids.ActionGroupoid.inverse G X

/-- The composable arrows of an action, formed over `S`, are those formed over `Y`. -/
noncomputable def actionCompositionDomainIso :
    pullback ((Over.map Y.hom).map (snd G X)) ((Over.map Y.hom).map γ[G,X]) ≅
      (Over.map Y.hom).obj (pullback (snd G X) γ[G,X]) :=
  (IsPullback.of_hasPullback _ _).isoIsPullback _ _ (overMap_preserves_pullback Y _ _ _ _ _)

/-- `actionCompositionDomainIso` is compatible with the first projections. -/
@[reassoc]
theorem actionCompositionDomainIso_hom_fst :
    (actionCompositionDomainIso Y G X).hom ≫
        (Over.map Y.hom).map (pullback.fst (snd G X) γ[G,X]) =
      pullback.fst _ _ :=
  IsPullback.isoIsPullback_hom_fst ..

/-- `actionCompositionDomainIso` is compatible with the second projections. -/
@[reassoc]
theorem actionCompositionDomainIso_hom_snd :
    (actionCompositionDomainIso Y G X).hom ≫
        (Over.map Y.hom).map (pullback.snd (snd G X) γ[G,X]) =
      pullback.snd _ _ :=
  IsPullback.isoIsPullback_hom_snd ..

/-- The composition of the action groupoid over `Y`, viewed over `S`. -/
noncomputable def actionComposition :
    pullback ((Over.map Y.hom).map (snd G X)) ((Over.map Y.hom).map γ[G,X]) ⟶
      (Over.map Y.hom).obj (G ⊗ X) :=
  (actionCompositionDomainIso Y G X).hom ≫
    (Over.map Y.hom).map (DCAG.Groupoids.ActionGroupoid.composition G X)

variable {Y G X}

/-- A composite of two arrows which come from arrows over `Y` comes from their composite. -/
private theorem lift_actionComposition {T : Over S} {TY : Over Y.left}
    {b : T ⟶ (Over.map Y.hom).obj TY} {f g : TY ⟶ G ⊗ X} (w : f ≫ snd G X = g ≫ γ[G,X])
    {f' g' : T ⟶ (Over.map Y.hom).obj (G ⊗ X)} (hf : b ≫ (Over.map Y.hom).map f = f')
    (hg : b ≫ (Over.map Y.hom).map g = g')
    (w' : f' ≫ (Over.map Y.hom).map (snd G X) = g' ≫ (Over.map Y.hom).map γ[G,X]) :
    pullback.lift f' g' w' ≫ actionComposition Y G X = b ≫ (Over.map Y.hom).map
      (pullback.lift f g w ≫ DCAG.Groupoids.ActionGroupoid.composition G X) := by
  rw [actionComposition, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  refine (overMap_preserves_pullback Y _ _ _ (snd G X) γ[G,X]).hom_ext ?_ ?_
  · rw [Category.assoc, actionCompositionDomainIso_hom_fst, pullback.lift_fst, Category.assoc,
      ← Functor.map_comp, pullback.lift_fst, hf]
  · rw [Category.assoc, actionCompositionDomainIso_hom_snd, pullback.lift_snd, Category.assoc,
      ← Functor.map_comp, pullback.lift_snd, hg]

/-- A generalized point over `S` of a scheme over `Y` comes from a generalized point over `Y`. -/
private theorem exists_comp_map_eq {T : Over S} {A : Over Y.left}
    (f : T ⟶ (Over.map Y.hom).obj A) :
    ∃ (TY : Over Y.left) (b : T ⟶ (Over.map Y.hom).obj TY) (fY : TY ⟶ A),
      b ≫ (Over.map Y.hom).map fY = f :=
  ⟨A, f, 𝟙 A, by rw [CategoryTheory.Functor.map_id, Category.comp_id]⟩

/-- Two generalized points over `S` with the same image come from two points over `Y` with the
same image. -/
private theorem exists_comp_map_eq₂ {T : Over S} {A B C : Over Y.left} {p : A ⟶ C} {q : B ⟶ C}
    {f : T ⟶ (Over.map Y.hom).obj A} {g : T ⟶ (Over.map Y.hom).obj B}
    (w : f ≫ (Over.map Y.hom).map p = g ≫ (Over.map Y.hom).map q) :
    ∃ (TY : Over Y.left) (b : T ⟶ (Over.map Y.hom).obj TY) (fY : TY ⟶ A) (gY : TY ⟶ B),
      fY ≫ p = gY ≫ q ∧ b ≫ (Over.map Y.hom).map fY = f ∧ b ≫ (Over.map Y.hom).map gY = g :=
  let h := overMap_preserves_pullback Y A B C p q
  ⟨_, h.lift f g w, _, _, pullback.condition, h.lift_fst f g w, h.lift_snd f g w⟩

variable (Y G X)

open DCAG.Groupoids.ActionGroupoid in
/-- The identity arrow at the target of an arrow is a left identity for it. -/
private theorem actionComposition_left_identity {T : Over S}
    (f : T ⟶ (Over.map Y.hom).obj (G ⊗ X))
    (w : (f ≫ (Over.map Y.hom).map γ[G,X] ≫ (Over.map Y.hom).map (identity G X)) ≫
      (Over.map Y.hom).map (snd G X) = f ≫ (Over.map Y.hom).map γ[G,X]) :
    pullback.lift _ _ w ≫ actionComposition Y G X = f := by
  obtain ⟨_, b, k, rfl⟩ := exists_comp_map_eq f
  rw [lift_actionComposition (b := b) (f := k ≫ γ[G,X] ≫ identity G X) (g := k)
    (by simp only [Category.assoc, identity_source, Category.comp_id])
    (by simp only [Functor.map_comp, Category.assoc]) rfl w,
    composition_left_identity]

open DCAG.Groupoids.ActionGroupoid in
/-- The identity arrow at the source of an arrow is a right identity for it. -/
private theorem actionComposition_right_identity {T : Over S}
    (f : T ⟶ (Over.map Y.hom).obj (G ⊗ X))
    (w : f ≫ (Over.map Y.hom).map (snd G X) =
      (f ≫ (Over.map Y.hom).map (snd G X) ≫ (Over.map Y.hom).map (identity G X)) ≫
        (Over.map Y.hom).map γ[G,X]) :
    pullback.lift _ _ w ≫ actionComposition Y G X = f := by
  obtain ⟨_, b, k, rfl⟩ := exists_comp_map_eq f
  rw [lift_actionComposition (b := b) (f := k) (g := k ≫ snd G X ≫ identity G X)
    (by simp only [Category.assoc, identity_target, Category.comp_id]) rfl
    (by simp only [Functor.map_comp, Category.assoc]) w,
    composition_right_identity]

open DCAG.Groupoids.ActionGroupoid in
/-- The composite of an inverse arrow with the arrow is an identity arrow. -/
private theorem actionComposition_left_inverse {T : Over S}
    (f : T ⟶ (Over.map Y.hom).obj (G ⊗ X))
    (w : (f ≫ (Over.map Y.hom).map (actionInverse Y G X)) ≫
      (Over.map Y.hom).map (snd G X) = f ≫ (Over.map Y.hom).map γ[G,X]) :
    pullback.lift _ _ w ≫ actionComposition Y G X =
      f ≫ (Over.map Y.hom).map (snd G X) ≫ (Over.map Y.hom).map (identity G X) := by
  obtain ⟨_, b, k, rfl⟩ := exists_comp_map_eq f
  rw [lift_actionComposition (b := b) (by rw [Category.assoc, inverse_source])
    (by simp only [actionInverse, Functor.map_comp, Category.assoc]) rfl w,
    composition_left_inverse, Functor.map_comp, Functor.map_comp, Category.assoc]

open DCAG.Groupoids.ActionGroupoid in
/-- The composite of an arrow with its inverse is an identity arrow. -/
private theorem actionComposition_right_inverse {T : Over S}
    (f : T ⟶ (Over.map Y.hom).obj (G ⊗ X))
    (w : f ≫ (Over.map Y.hom).map (snd G X) =
      (f ≫ (Over.map Y.hom).map (actionInverse Y G X)) ≫ (Over.map Y.hom).map γ[G,X]) :
    pullback.lift _ _ w ≫ actionComposition Y G X =
      f ≫ (Over.map Y.hom).map γ[G,X] ≫ (Over.map Y.hom).map (identity G X) := by
  obtain ⟨_, b, k, rfl⟩ := exists_comp_map_eq f
  rw [lift_actionComposition (b := b) (by rw [Category.assoc, inverse_target]) rfl
    (by simp only [actionInverse, Functor.map_comp, Category.assoc]) w,
    composition_right_inverse, Functor.map_comp, Functor.map_comp, Category.assoc]

open DCAG.Groupoids.ActionGroupoid in
/-- Composition in the action groupoid is associative on generalized points over `S`. -/
private theorem actionComposition_assoc {T : Over S}
    (f g h : T ⟶ (Over.map Y.hom).obj (G ⊗ X))
    (wfg : f ≫ (Over.map Y.hom).map (snd G X) = g ≫ (Over.map Y.hom).map γ[G,X])
    (wgh : g ≫ (Over.map Y.hom).map (snd G X) = h ≫ (Over.map Y.hom).map γ[G,X])
    (w₁ : (pullback.lift f g wfg ≫ actionComposition Y G X) ≫ (Over.map Y.hom).map (snd G X) =
      h ≫ (Over.map Y.hom).map γ[G,X])
    (w₂ : f ≫ (Over.map Y.hom).map (snd G X) =
      (pullback.lift g h wgh ≫ actionComposition Y G X) ≫ (Over.map Y.hom).map γ[G,X]) :
    pullback.lift (pullback.lift f g wfg ≫ actionComposition Y G X) h w₁ ≫
        actionComposition Y G X =
      pullback.lift f (pullback.lift g h wgh ≫ actionComposition Y G X) w₂ ≫
        actionComposition Y G X := by
  obtain ⟨T₁, b₁, f₁, g₁, w, rfl, rfl⟩ := exists_comp_map_eq₂ wfg
  obtain ⟨T₂, b, k, h₂, w', rfl, rfl⟩ := exists_comp_map_eq₂ (p := g₁ ≫ snd G X) (q := γ[G,X])
    (f := b₁) (g := h)
    (by rw [Functor.map_comp, ← Category.assoc]; exact wgh)
  have hf : b ≫ (Over.map Y.hom).map (k ≫ f₁) =
      (b ≫ (Over.map Y.hom).map k) ≫ (Over.map Y.hom).map f₁ := by
    rw [Functor.map_comp, Category.assoc]
  have hg : b ≫ (Over.map Y.hom).map (k ≫ g₁) =
      (b ≫ (Over.map Y.hom).map k) ≫ (Over.map Y.hom).map g₁ := by
    rw [Functor.map_comp, Category.assoc]
  have wfgY : (k ≫ f₁) ≫ snd G X = (k ≫ g₁) ≫ γ[G,X] := by rw [Category.assoc, w, Category.assoc]
  have wghY : (k ≫ g₁) ≫ snd G X = h₂ ≫ γ[G,X] := by rw [Category.assoc, w']
  have w₁Y : (pullback.lift _ _ wfgY ≫ composition G X) ≫ snd G X = h₂ ≫ γ[G,X] := by
    rw [Category.assoc, composition_source, pullback.lift_snd_assoc, wghY]
  have w₂Y : (k ≫ f₁) ≫ snd G X = (pullback.lift _ _ wghY ≫ composition G X) ≫ γ[G,X] := by
    rw [Category.assoc (pullback.lift _ _ _), composition_target, pullback.lift_fst_assoc, wfgY]
  rw [lift_actionComposition w₁Y (lift_actionComposition wfgY hf hg wfg).symm rfl,
    lift_actionComposition w₂Y hf (lift_actionComposition wghY hg rfl wgh).symm,
    composition_assoc G X _ _ _ _ wfgY wghY]

open DCAG.Groupoids.ActionGroupoid in
/-- The groupoid scheme over `S` with objects `X` and arrows `G ×_Y X`, the source `(g, x) ↦ x` and
the target `(g, x) ↦ g • x`.  Stacks 0444 is about group algebraic spaces; this is its case of a
group scheme `G` over `Y` acting on a scheme `X`. -/
@[stacks 0444 "the case of a group scheme acting on a scheme"]
noncomputable def actionGroupoidScheme : DCAG.Groupoids.GroupoidScheme S where
  objects := (Over.map Y.hom).obj X
  arrows := (Over.map Y.hom).obj (G ⊗ X)
  source := (Over.map Y.hom).map (snd G X)
  target := (Over.map Y.hom).map γ[G,X]
  comp := actionComposition Y G X
  identity := (Over.map Y.hom).map (identity G X)
  inverse := (Over.map Y.hom).map (actionInverse Y G X)
  source_identity := by rw [← Functor.map_comp, identity_source, CategoryTheory.Functor.map_id]
  target_identity := by rw [← Functor.map_comp, identity_target, CategoryTheory.Functor.map_id]
  source_inverse := by rw [← Functor.map_comp, actionInverse, inverse_source]
  target_inverse := by rw [← Functor.map_comp, actionInverse, inverse_target]
  source_comp := by
    rw [actionComposition, Category.assoc, ← Functor.map_comp, composition_source,
      Functor.map_comp, actionCompositionDomainIso_hom_snd_assoc]
  target_comp := by
    rw [actionComposition, Category.assoc, ← Functor.map_comp, composition_target,
      Functor.map_comp, actionCompositionDomainIso_hom_fst_assoc]
  left_identity T f w := by exact actionComposition_left_identity Y G X f w
  right_identity T f w := by exact actionComposition_right_identity Y G X f w
  left_inverse T f w := by exact actionComposition_left_inverse Y G X f w
  right_inverse T f w := by exact actionComposition_right_inverse Y G X f w
  assoc T f g h wfg wgh w₁ w₂ := by
    exact actionComposition_assoc Y G X f g h wfg wgh w₁ w₂

/-- A groupoid scheme equipped with the precise identifications of its objects, arrows, and
structure morphisms with those arising from an action. -/
structure ActionGroupoidConstruction where
  /-- The resulting groupoid scheme over `S`. -/
  groupoid : DCAG.Groupoids.GroupoidScheme S
  /-- The scheme of objects is `X`, viewed over `S`. -/
  objects_eq : groupoid.objects = (Over.map Y.hom).obj X
  /-- The scheme of arrows is `G ×_Y X`, viewed over `S`. -/
  arrows_eq : groupoid.arrows = (Over.map Y.hom).obj (G ⊗ X)
  /-- The source map is the projection `(g, x) ↦ x`. -/
  source_eq : HEq groupoid.source ((Over.map Y.hom).map (snd G X))
  /-- The target map is the action `(g, x) ↦ g • x`. -/
  target_eq : HEq groupoid.target ((Over.map Y.hom).map γ[G,X])
  /-- The canonical identification of the two presentations of the scheme of composable
  arrows. -/
  compositionDomainIso :
    pullback
        ((Over.map Y.hom).map (snd G X))
        ((Over.map Y.hom).map γ[G,X]) ≅
      (Over.map Y.hom).obj (pullback (snd G X) γ[G,X])
  /-- The identification `compositionDomainIso` is compatible with the first projections. -/
  compositionDomainIso_fst :
    compositionDomainIso.hom ≫
        (Over.map Y.hom).map (pullback.fst (snd G X) γ[G,X]) =
      pullback.fst
        ((Over.map Y.hom).map (snd G X))
        ((Over.map Y.hom).map γ[G,X])
  /-- The identification `compositionDomainIso` is compatible with the second projections. -/
  compositionDomainIso_snd :
    compositionDomainIso.hom ≫
        (Over.map Y.hom).map (pullback.snd (snd G X) γ[G,X]) =
      pullback.snd
        ((Over.map Y.hom).map (snd G X))
        ((Over.map Y.hom).map γ[G,X])
  /-- Composition is the composition of the action groupoid over `Y`, transported along
  `compositionDomainIso`. -/
  comp_eq : HEq groupoid.comp
    (compositionDomainIso.hom ≫
      (Over.map Y.hom).map (DCAG.Groupoids.ActionGroupoid.composition G X))
  /-- The identity map is `x ↦ (1, x)`. -/
  identity_eq : HEq groupoid.identity
    ((Over.map Y.hom).map (DCAG.Groupoids.ActionGroupoid.identity G X))
  /-- The inverse map is `(g, x) ↦ (g⁻¹, g • x)`. -/
  inverse_eq : HEq groupoid.inverse ((Over.map Y.hom).map (actionInverse Y G X))

/-- The action groupoid scheme of a group scheme action, with objects `X`, arrows `G ×_Y X`,
and the source, target, composition, identity, and inverse maps given by the standard
formulas. -/
@[stacks 0234, sga "3 V 10.2"]
noncomputable def groupoidSchemeOfAction : ActionGroupoidConstruction Y G X where
  groupoid := actionGroupoidScheme Y G X
  objects_eq := rfl
  arrows_eq := rfl
  source_eq := HEq.rfl
  target_eq := HEq.rfl
  compositionDomainIso := actionCompositionDomainIso Y G X
  compositionDomainIso_fst := actionCompositionDomainIso_hom_fst Y G X
  compositionDomainIso_snd := actionCompositionDomainIso_hom_snd Y G X
  comp_eq := HEq.rfl
  identity_eq := HEq.rfl
  inverse_eq := HEq.rfl

end AlgebraicGeometry

end
