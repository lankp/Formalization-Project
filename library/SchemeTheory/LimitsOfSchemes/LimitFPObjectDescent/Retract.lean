/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitFPObjectDescent/Retract.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Basic

/-!
# Descending a retract of a base change along a cofiltered limit

Let a scheme be the limit of a cofiltered system of quasi-compact and quasi-separated schemes whose
transition morphisms are affine, and let `X` be a scheme over that limit. If `X` is a retract, over
the limit, of the base change of a scheme of finite presentation over one stage, then `X` itself is
the base change of a scheme of finite presentation over some stage.

## Main results

* `AlgebraicGeometry.LimitFPObjectDescent.finitePresentation_of_retract`: finite presentation is
  stable under retracts in an over category.
* `AlgebraicGeometry.LimitFPObjectDescent.exists_model_of_retract`: a retract of a base change of a
  scheme of finite presentation over a stage is itself such a base change.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace AlgebraicGeometry

namespace LimitFPObjectDescent

/-- Finite presentation is stable under retracts in an over category: if `X` is a retract of `Y`
over `S` and `Y` is of finite presentation over `S`, then so is `X`. -/
theorem finitePresentation_of_retract {S : Scheme.{u}} {X Y : Over S}
    (s : X ⟶ Y) (r : Y ⟶ X) (hsr : s ≫ r = 𝟙 X) (hY : FinitePresentation Y.hom) :
    FinitePresentation X.hom := by
  obtain ⟨_, _, _⟩ := hY
  have : LocallyOfFiniteType (r.left ≫ X.hom) := by rw [Over.w r]; infer_instance
  have : QuasiSeparated (r.left ≫ X.hom) := by rw [Over.w r]; infer_instance
  have : LocallyOfFiniteType r.left := locallyOfFiniteType_of_comp r.left X.hom
  have : QuasiSeparated r.left := QuasiSeparated.of_comp r.left X.hom
  obtain ⟨_, _, _⟩ := finitePresentation_of_comp s.left r.left (by
    rw [← Over.comp_left, hsr, Over.id_left]
    exact ⟨inferInstance, inferInstance, inferInstance⟩)
  rw [← Over.w s]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Let `r ≫ s` be a split idempotent of `W`. If it corresponds, under an isomorphism `F Q ≅ W`, to
the image under a functor `F` of a split idempotent `t ≫ z` of `Q`, the two retracts correspond
too. -/
private theorem nonempty_iso_map_of_split {C E : Type*} [Category C] [Category E] (F : C ⥤ E)
    {X W : E} {Q Z : C} (s : X ⟶ W) (r : W ⟶ X) (hsr : s ≫ r = 𝟙 X) (z : Z ⟶ Q) (t : Q ⟶ Z)
    (hzt : z ≫ t = 𝟙 Z) (δ : F.obj Q ≅ W) (hδ : F.map (t ≫ z) ≫ δ.hom = δ.hom ≫ r ≫ s) :
    Nonempty (X ≅ F.obj Z) := by
  have hzt' : F.map z ≫ F.map t = 𝟙 _ := by rw [← F.map_comp, hzt, F.map_id]
  rw [F.map_comp, Category.assoc] at hδ
  refine ⟨⟨s ≫ δ.inv ≫ F.map t, F.map z ≫ δ.hom ≫ r, ?_, ?_⟩⟩
  · simp only [Category.assoc, reassoc_of% hδ, δ.inv_hom_id_assoc, reassoc_of% hsr, hsr]
  · simp only [Category.assoc, ← reassoc_of% hδ, δ.hom_inv_id_assoc, reassoc_of% hzt', hzt']

variable {I : Type v} [Category.{w} I] [IsCofiltered I] [EssentiallySmall.{u} I]
  (D : I ⥤ Scheme.{u}) (c : Cone D)
  [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
  [∀ i : I, CompactSpace (D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]

/-- An idempotent of the base change to the limit of a scheme of finite presentation over a stage
comes from an idempotent at a later stage. -/
private theorem exists_idempotent_model (hc : IsLimit c) (i : I) (Y : Over (D.obj i))
    (hY : FinitePresentation Y.hom)
    (p : (Over.pullback (c.π.app i)).obj Y ⟶ (Over.pullback (c.π.app i)).obj Y) (hp : p ≫ p = p) :
    ∃ (k : I) (Q : Over (D.obj k)) (q : Q ⟶ Q)
      (δ : (Over.pullback (c.π.app k)).obj Q ≅ (Over.pullback (c.π.app i)).obj Y),
      FinitePresentation Q.hom ∧ q ≫ q = q ∧
        (Over.pullback (c.π.app k)).map q ≫ δ.hom = δ.hom ≫ p := by
  obtain ⟨j, e, g, α, β, hα, hβ, hg⟩ := exists_morphism_after_baseChange D c hc i Y Y hY hY p
  obtain rfl : α = β :=
    (iso_eq_overPullbackCompIso _ _ _ (c.w e) Y α hα).trans
      (iso_eq_overPullbackCompIso _ _ _ (c.w e) Y β hβ).symm
  have hYj : FinitePresentation ((Over.pullback (D.map e)).obj Y).hom :=
    finitePresentation_overPullbackObj _ Y hY
  have hgg : (Over.pullback (c.π.app j)).map (g ≫ g) = (Over.pullback (c.π.app j)).map g := by
    apply (cancel_mono α.hom).1
    rw [Functor.map_comp, Category.assoc, ← hg, ← Category.assoc, ← hg, Category.assoc, hp, hg]
  obtain ⟨k, a, ha⟩ := eventually_eq_of_baseChange_eq D c hc j _ _ hYj hYj (g ≫ g) g hgg
  refine ⟨k, _, (Over.pullback (D.map a)).map g, overPullbackCompIso (D.map a) (c.π.app k)
    (c.π.app j) (c.w a) _ ≪≫ α, finitePresentation_overPullbackObj _ _ hYj,
    by rw [← Functor.map_comp]; exact ha, ?_⟩
  rw [Iso.trans_hom, ← Category.assoc,
    ← overPullbackCompIso_naturality (D.map a) (c.π.app k) (c.π.app j) (c.w a) g,
    Category.assoc, Category.assoc, hg]

/-- A scheme over the limit which is a retract of the base change of a scheme of finite presentation
over some stage is itself the base change of a scheme of finite presentation over some stage. -/
theorem exists_model_of_retract (hc : IsLimit c) (X : Over c.pt) (i : I) (Y : Over (D.obj i))
    (hY : FinitePresentation Y.hom) (s : X ⟶ (Over.pullback (c.π.app i)).obj Y)
    (r : (Over.pullback (c.π.app i)).obj Y ⟶ X) (hsr : s ≫ r = 𝟙 X) :
    ∃ (j : I) (Xⱼ : Over (D.obj j)), FinitePresentation Xⱼ.hom ∧
      Nonempty (X ≅ (Over.pullback (c.π.app j)).obj Xⱼ) := by
  obtain ⟨k, Q, q, δ, hQ, hq, hδ⟩ := exists_idempotent_model D c hc i Y hY (r ≫ s)
    (by rw [Category.assoc, reassoc_of% hsr])
  have : IsIdempotentComplete (Over (D.obj k)) :=
    (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).2
      (fun _ _ _ ↦ inferInstance)
  obtain ⟨Z, z, t, hzt, rfl⟩ := IsIdempotentComplete.idempotents_split _ q hq
  exact ⟨k, Z, finitePresentation_of_retract z t hzt hQ,
    nonempty_iso_map_of_split (Over.pullback (c.π.app k)) s r hsr z t hzt δ hδ⟩

end LimitFPObjectDescent

end AlgebraicGeometry
