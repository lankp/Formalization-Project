/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; split into modules; names.
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Base change along a composite

## Main definitions

* `AlgebraicGeometry.Space.iteratedBaseChangeIso`: the base change along `p` and then along `q` is
  that along `q ≫ p`.

## Main results

* `AlgebraicGeometry.Space.isPullback_diagonal_of_kernelPair_comp`,
  `AlgebraicGeometry.Space.prop_lift_of_isPullback_comp`: the kernel pairs of `q`, of `y` and of
  `q ≫ y`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

variable {A : Type*} [Category* A]

/-- The second projections of two fibre products of the same morphisms have the same properties. -/
theorem prop_snd_iff_of_isPullback (P : MorphismProperty A) [P.RespectsIso]
    {X Y Z W W' : A} {f : X ⟶ Z} {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    {a' : W' ⟶ X} {b' : W' ⟶ Y} (h : IsPullback a b f g) (h' : IsPullback a' b' f g) :
    P b ↔ P b' := by
  rw [← h.isoIsPullback_hom_snd X Y h']
  exact P.cancel_left_of_respectsIso (h.isoIsPullback X Y h').hom b'

variable [HasPullbacks A]

/-- The base change along `q` of `r : X ⟶ Y`, as a morphism over `Y`, has a property if and only if
the second projection of `X ×_Y Z` has it. -/
theorem prop_overPullback_map_left_iff_pullback_snd (P : MorphismProperty A)
    [P.RespectsIso] {X Y Z : A} (r : X ⟶ Y) (q : Z ⟶ Y) :
    P ((Over.pullback q).map (Over.homMk r : Over.mk r ⟶ Over.mk (𝟙 Y))).left ↔
      P (pullback.snd r q) := by
  have hw := Over.w ((Over.pullback q).map (Over.homMk r : Over.mk r ⟶ Over.mk (𝟙 Y)))
  change _ ≫ pullback.snd (𝟙 Y) q = pullback.snd r q at hw
  rw [← hw, P.cancel_right_of_respectsIso]

end CategoryTheory

namespace AlgebraicGeometry.Space

attribute [local simp] pullback.lift_fst pullback.lift_snd
  pullback.lift_fst_assoc pullback.lift_snd_assoc

/-- The base change along `p` and then along `q` is that along `r = q ≫ p`. -/
noncomputable def iteratedBaseChangeIso
    {C : Type*} [Category* C] [HasPullbacks C]
    {X X' X'' : C} (p : X' ⟶ X) (q : X'' ⟶ X') (r : X'' ⟶ X)
    (h : q ≫ p = r) (Y : Over X) :
    (Over.pullback q).obj ((Over.pullback p).obj Y) ≅ (Over.pullback r).obj Y := by
  refine Over.isoMk
    { hom := pullback.lift
        (pullback.fst (pullback.snd Y.hom p) q ≫ pullback.fst Y.hom p)
        (pullback.snd (pullback.snd Y.hom p) q) (by
          simp only [Category.assoc, pullback.condition]
          rw [← Category.assoc, pullback.condition, Category.assoc, h])
      inv := pullback.lift
        (pullback.lift (pullback.fst Y.hom r) (pullback.snd Y.hom r ≫ q)
          (by rw [Category.assoc, h]; exact pullback.condition))
        (pullback.snd Y.hom r) (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · apply pullback.hom_ext <;> simp [Category.assoc, pullback.condition]
        · simp
      inv_hom_id := by
        apply pullback.hom_ext <;> simp [Category.assoc] } (by simp)

/-- The morphism of `iteratedBaseChangeIso`. -/
theorem iteratedBaseChangeIso_hom_left
    {C : Type*} [Category* C] [HasPullbacks C]
    {X X' X'' : C} (p : X' ⟶ X) (q : X'' ⟶ X') (r : X'' ⟶ X)
    (h : q ≫ p = r) (Y : Over X) :
    (iteratedBaseChangeIso p q r h Y).hom.left =
      pullback.lift (pullback.fst (pullback.snd Y.hom p) q ≫ pullback.fst Y.hom p)
        (pullback.snd (pullback.snd Y.hom p) q)
        (by
          simp only [Category.assoc, pullback.condition]
          rw [← Category.assoc, pullback.condition, Category.assoc, h]) := rfl

/-- `iteratedBaseChangeIso` commutes with the projections to `Y`. -/
theorem iteratedBaseChangeIso_hom_fst
    {C : Type*} [Category* C] [HasPullbacks C]
    {X X' X'' : C} (p : X' ⟶ X) (q : X'' ⟶ X') (r : X'' ⟶ X)
    (h : q ≫ p = r) (Y : Over X) :
    (iteratedBaseChangeIso p q r h Y).hom.left ≫ pullback.fst Y.hom r =
      pullback.fst (pullback.snd Y.hom p) q ≫ pullback.fst Y.hom p := by
  simp [iteratedBaseChangeIso]

/-- The kernel pair of `q` is the base change of the diagonal of `y` to the kernel pair of `q ≫ y`.
-/
theorem isPullback_diagonal_of_kernelPair_comp
    {C : Type*} [Category* C] [HasPullbacks C]
    {A X T R KW : C} (q : A ⟶ X) (y : X ⟶ T)
    {kt ks : KW ⟶ A} (hKW : IsPullback kt ks (q ≫ y) (q ≫ y))
    {sR tR : R ⟶ A} (hR : IsPullback sR tR q q)
    (ρ : R ⟶ KW) (hρ₁ : ρ ≫ kt = sR) (hρ₂ : ρ ≫ ks = tR) :
    IsPullback ρ (sR ≫ q)
      (pullback.lift (kt ≫ q) (ks ≫ q) (by simpa only [Category.assoc] using hKW.w))
      (pullback.diagonal y) := by
  let δ := pullback.lift (kt ≫ q) (ks ≫ q) (by simpa only [Category.assoc] using hKW.w)
  have hc : CommSq ρ (sR ≫ q) δ (pullback.diagonal y) := by
    refine ⟨pullback.hom_ext ?_ ?_⟩
    · simp [δ, reassoc_of% hρ₁]
    · simp [δ, reassoc_of% hρ₂, hR.w]
  have hfst (c : PullbackCone δ (pullback.diagonal y)) : c.fst ≫ kt ≫ q = c.snd := by
    simpa [δ] using c.condition =≫ pullback.fst y y
  have hsnd (c : PullbackCone δ (pullback.diagonal y)) : c.fst ≫ ks ≫ q = c.snd := by
    simpa [δ] using c.condition =≫ pullback.snd y y
  refine IsPullback.of_isLimit' hc (PullbackCone.IsLimit.mk hc.w
    (fun c ↦ hR.lift (c.fst ≫ kt) (c.fst ≫ ks)
      (by simpa only [Category.assoc] using (hfst c).trans (hsnd c).symm))
    (fun c ↦ hKW.hom_ext ?_ ?_) (fun c ↦ ?_) (fun c m h₁ h₂ ↦ hR.hom_ext ?_ ?_))
  · simp only [Category.assoc, hρ₁, IsPullback.lift_fst]
  · simp only [Category.assoc, hρ₂, IsPullback.lift_snd]
  · rw [IsPullback.lift_fst_assoc, Category.assoc, hfst c]
  · simp only [IsPullback.lift_fst, ← hρ₁, reassoc_of% h₁]
  · simp only [IsPullback.lift_snd, ← hρ₂, reassoc_of% h₁]

/-- For `u : U ⟶ P` and `a : P ⟶ V`, the fibre product of `u ≫ a` and `q` is that of `u` and
`P ×_V W ⟶ P`. -/
theorem isPullback_lift_comp {C : Type*} [Category* C] [HasPullbacks C] {U P V W : C}
    (u : U ⟶ P) (a : P ⟶ V) (q : W ⟶ V) :
    IsPullback (pullback.fst (u ≫ a) q)
      (pullback.lift (f := a) (g := q) (pullback.fst (u ≫ a) q ≫ u) (pullback.snd (u ≫ a) q)
        (by rw [Category.assoc, pullback.condition])) u (pullback.fst a q) := by
  refine IsPullback.of_bot (h₂₁ := pullback.fst a q) (v₂₁ := pullback.snd a q) (v₂₂ := a)
    (h₃₁ := q) ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback a q)
  simpa only [pullback.lift_snd] using IsPullback.of_hasPullback (u ≫ a) q

/-- Let `P` be stable under base change and composition and let `q` have `P`. Then the morphism
from the kernel pair of `q ≫ y` to that of `y` has `P`. -/
theorem prop_lift_of_isPullback_comp {C : Type*} [Category* C] [HasPullbacks C]
    (P : MorphismProperty C) [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
    {A X T K : C} {q : A ⟶ X}
    (hq : P q) {y : X ⟶ T} {k₁ k₂ : K ⟶ A} (hK : IsPullback k₁ k₂ (q ≫ y) (q ≫ y)) :
    P (pullback.lift (k₁ ≫ q) (k₂ ≫ q) (by simpa only [Category.assoc] using hK.w) :
      K ⟶ pullback y y) := by
  let g₁ : K ⟶ pullback (q ≫ y) y := pullback.lift k₁ (k₂ ≫ q)
    (by simpa only [Category.assoc] using hK.w)
  let g₂ : pullback (q ≫ y) y ⟶ pullback y y :=
    pullback.lift (pullback.fst (q ≫ y) y ≫ q) (pullback.snd (q ≫ y) y)
      (by rw [Category.assoc]; exact pullback.condition)
  have hg₁ : IsPullback g₁ k₂ (pullback.snd (q ≫ y) y) q := by
    refine IsPullback.of_right (h₂₂ := y) ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback (q ≫ y) y)
    rwa [pullback.lift_fst]
  have hg₂ : IsPullback (pullback.fst (q ≫ y) y) g₂ q (pullback.fst y y) :=
    isPullback_lift_comp q y y
  have h : pullback.lift (k₁ ≫ q) (k₂ ≫ q) (by simpa only [Category.assoc] using hK.w) =
      g₁ ≫ g₂ := by
    apply pullback.hom_ext <;> simp [g₁, g₂]
  rw [h]
  exact P.comp_mem _ _ (P.of_isPullback hg₁.flip hq) (P.of_isPullback hg₂ hq)

end AlgebraicGeometry.Space
