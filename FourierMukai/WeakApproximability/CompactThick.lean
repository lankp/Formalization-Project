/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.WeakApproximability.CompactAb
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# The compact objects form a thick subcategory

This file proves that `IsCompactAb` is closed under retracts and distinguished
triangles, and hence under taking the thick triangulated envelope of a compact
object.  The triangle argument uses the contravariant Hom long exact sequence,
finite-support direct sums in `AddCommGrpCat`, and the additive five lemma.
No coproduct-exactness assumption on the pretriangulated category is needed.

## Main definitions

* `FourierMukai.WeakApproximability.compactObjectProperty`: The compact objects (`IsCompactAb`),
  as a property of objects.

## Main results

* `FourierMukai.WeakApproximability.leftComp_comp_sumMap`: The comparison squares for finite-support
  direct sums commute.
* `FourierMukai.WeakApproximability.dfinsupp_exact`: Exactness is preserved by finite-support direct
  sums.
* `FourierMukai.WeakApproximability.isCompactAb_obj₃`: Compactness passes to the cone of a morphism
  between compact objects.
-/

@[expose] public section

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open scoped ZeroObject

universe w v u

section

variable {C : Type u} [Category.{v} C] [Preadditive C]

private lemma leftComp_apply {X Y : C} (A : C) (f : X ⟶ Y) (g : Y ⟶ A) :
    Preadditive.leftComp A f g = f ≫ g := rfl

/-- The comparison squares for finite-support direct sums commute. -/
lemma leftComp_comp_sumMap {J : Type w} [DecidableEq J] {X Y : C} (t : X ⟶ Y)
    {f : J → C} (c : Cofan f) :
    (Preadditive.leftComp c.pt t).comp (sumMap Y c) =
      (sumMap X c).comp
        (DFinsupp.mapRange.addMonoidHom (fun j ↦ Preadditive.leftComp (f j) t)) := by
  apply DFinsupp.addHom_ext
  intro j x
  have h₁ : sumMap Y c (DFinsupp.single j x) = x ≫ c.inj j :=
    DirectSum.toAddMonoid_of (fun i ↦ Preadditive.rightComp Y (c.inj i)) j x
  have h₂ : sumMap X c (DFinsupp.single j (t ≫ x)) = (t ≫ x) ≫ c.inj j :=
    DirectSum.toAddMonoid_of (fun i ↦ Preadditive.rightComp X (c.inj i)) j (t ≫ x)
  have h₃ : DFinsupp.mapRange.addMonoidHom (fun j ↦ Preadditive.leftComp (f j) t)
      (DFinsupp.single j x) = (DFinsupp.single j (t ≫ x) : Π₀ j, (X ⟶ f j)) :=
    DFinsupp.mapRange_single (hf := fun _ ↦ map_zero _)
  exact (congrArg (t ≫ ·) h₁).trans
    ((Category.assoc _ _ _).symm.trans (h₂.symm.trans (congrArg (sumMap X c) h₃.symm)))

/-- Exactness is preserved by finite-support direct sums. -/
lemma dfinsupp_exact {J : Type w}
    {A B D : J → Type v} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
    [∀ j, AddCommGroup (D j)]
    (f₁ : ∀ j, A j →+ B j) (f₂ : ∀ j, B j →+ D j)
    (h : ∀ j, Function.Exact (f₁ j) (f₂ j)) :
    Function.Exact (DFinsupp.mapRange.addMonoidHom f₁)
      (DFinsupp.mapRange.addMonoidHom f₂) := by
  classical
  intro y
  constructor
  · intro hy
    have hj (j : J) : f₂ j (y j) = 0 :=
      congrArg (fun z ↦ z j) hy
    choose x hx using fun j ↦ ((h j) (y j)).1 (hj j)
    let z : Π₀ j, A j := DFinsupp.mk y.support (fun j ↦ x j.1)
    refine ⟨z, ?_⟩
    ext j
    by_cases hj' : j ∈ y.support
    · simpa [z, hj'] using hx j
    · have hyj : y j = 0 := by simpa using hj'
      simp [z, hj', hyj]
  · rintro ⟨z, rfl⟩
    ext j
    exact (h j).apply_apply_eq_zero (z j)

section TriangleCompactness

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- For a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` with first morphism `f`, the sequence
$\operatorname{Hom}(Y[1], A) \to \operatorname{Hom}(X[1], A) \to \operatorname{Hom}(Z, A)$, whose
first map is the composition with $-f[1]$, is exact. -/
lemma exact_precomp_rotate_mor₃_mor₃ (T : Triangle C) (hT : T ∈ distTriang C)
    (A : C) : Function.Exact (Preadditive.leftComp A (-T.mor₁⟦(1 : ℤ)⟧'))
      (Preadditive.leftComp A T.mor₃) := by
  intro x
  constructor
  · intro hx
    obtain ⟨g, hg⟩ := T.rotate.yoneda_exact₃ (rot_of_distTriang _ hT) x hx
    exact ⟨g, hg.symm⟩
  · rintro ⟨y, rfl⟩
    simp only [leftComp_apply]
    have hzero : T.mor₃ ≫ (-T.mor₁⟦(1 : ℤ)⟧') = 0 :=
      comp_distTriang_mor_zero₂₃ T.rotate (rot_of_distTriang _ hT)
    rw [← Category.assoc, hzero, zero_comp]

/-- For a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧`, the sequence $\operatorname{Hom}(X[1], A) \to
\operatorname{Hom}(Z, A) \to \operatorname{Hom}(Y, A)$ is exact. -/
lemma exact_precomp_mor₃_mor₂ (T : Triangle C) (hT : T ∈ distTriang C)
    (A : C) : Function.Exact (Preadditive.leftComp A T.mor₃)
      (Preadditive.leftComp A T.mor₂) := by
  intro z
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := T.yoneda_exact₃ hT z hz
    exact ⟨x, hx.symm⟩
  · rintro ⟨x, rfl⟩
    simp only [leftComp_apply]
    rw [← Category.assoc, comp_distTriang_mor_zero₂₃ _ hT, zero_comp]

/-- For a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧`, the sequence $\operatorname{Hom}(Z, A) \to
\operatorname{Hom}(Y, A) \to \operatorname{Hom}(X, A)$ is exact. -/
lemma exact_precomp_mor₂_mor₁ (T : Triangle C) (hT : T ∈ distTriang C)
    (A : C) : Function.Exact (Preadditive.leftComp A T.mor₂)
      (Preadditive.leftComp A T.mor₁) := by
  intro y
  constructor
  · intro hy
    obtain ⟨z, hz⟩ := T.yoneda_exact₂ hT y hy
    exact ⟨z, hz.symm⟩
  · rintro ⟨z, rfl⟩
    simp only [leftComp_apply]
    rw [← Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, zero_comp]

/-- Compactness passes to the cone of a morphism between compact objects. -/
lemma isCompactAb_obj₃ (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : IsCompactAb.{w} T.obj₁) (h₂ : IsCompactAb.{w} T.obj₂) : IsCompactAb.{w} T.obj₃ := by
  have h₁' : IsCompactAb.{w} (T.obj₁⟦(1 : ℤ)⟧) := isCompactAb_shift _ _ h₁
  have h₂' : IsCompactAb.{w} (T.obj₂⟦(1 : ℤ)⟧) := isCompactAb_shift _ _ h₂
  refine (isCompactAb_iff_bijective_of_isColimit _).2 fun J _ f c hc ↦ ?_
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (leftComp_comp_sumMap (-T.mor₁⟦(1 : ℤ)⟧') c)
    (leftComp_comp_sumMap T.mor₃ c)
    (leftComp_comp_sumMap T.mor₂ c)
    (leftComp_comp_sumMap T.mor₁ c)
    (dfinsupp_exact _ _ (fun j ↦ exact_precomp_rotate_mor₃_mor₃ T hT (f j)))
    (dfinsupp_exact _ _ (fun j ↦ exact_precomp_mor₃_mor₂ T hT (f j)))
    (dfinsupp_exact _ _ (fun j ↦ exact_precomp_mor₂_mor₁ T hT (f j)))
    (exact_precomp_rotate_mor₃_mor₃ T hT c.pt)
    (exact_precomp_mor₃_mor₂ T hT c.pt)
    (exact_precomp_mor₂_mor₁ T hT c.pt)
    (bijective_sumMap_of_isColimit h₂' hc).surjective
    (bijective_sumMap_of_isColimit h₁' hc)
    (bijective_sumMap_of_isColimit h₂ hc)
    (bijective_sumMap_of_isColimit h₁ hc).injective

/-- If the outer terms of a distinguished triangle are compact, so is the middle one. -/
lemma isCompactAb_obj₂ (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : IsCompactAb.{w} T.obj₁) (h₃ : IsCompactAb.{w} T.obj₃) : IsCompactAb.{w} T.obj₂ :=
  isCompactAb_obj₃ T.invRotate (inv_rot_of_distTriang _ hT)
    (isCompactAb_shift _ _ h₃) h₁

end TriangleCompactness

section CompactObjectProperty

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

omit [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- For a retract `X` of `Y`, the map $\operatorname{Hom}(X, A) \to \operatorname{Hom}(Y, A)$ given
by the retraction, followed by the map $\operatorname{Hom}(Y, A) \to \operatorname{Hom}(X, A)$ given
by the inclusion, is the identity. -/
lemma leftComp_comp_leftComp_retract {X Y : C} (r : Retract X Y) (A : C) :
    (Preadditive.leftComp A r.i).comp (Preadditive.leftComp A r.r) = AddMonoidHom.id _ := by
  ext f
  simp only [AddMonoidHom.comp_apply, leftComp_apply, AddMonoidHom.id_apply]
  rw [← Category.assoc, r.retract, Category.id_comp]

omit [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- For a retract `X` of `Y` and a family of objects $f_j$, the map $\bigoplus_j
\operatorname{Hom}(X, f_j) \to \bigoplus_j \operatorname{Hom}(Y, f_j)$ given by the retraction,
followed by the map back given by the inclusion, is the identity. -/
lemma dfinsupp_precomp_retract {J : Type w} {X Y : C}
    (r : Retract X Y) (f : J → C) :
    (DFinsupp.mapRange.addMonoidHom (fun j ↦ Preadditive.leftComp (f j) r.i)).comp
      (DFinsupp.mapRange.addMonoidHom (fun j ↦ Preadditive.leftComp (f j) r.r)) =
        AddMonoidHom.id _ := by
  classical
  ext z j
  simp only [AddMonoidHom.comp_apply, DFinsupp.mapRange.addMonoidHom_apply,
    DFinsupp.mapRange_apply, leftComp_apply, AddMonoidHom.id_apply]
  rw [← Category.assoc, r.retract, Category.id_comp]

omit [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- Let `X` be a retract of `Y` and let `c` be a cofan on a family of objects $f_j$. If the map
$\bigoplus_j \operatorname{Hom}(Y, f_j) \to \operatorname{Hom}(Y, c)$ is bijective, then so is the
map $\bigoplus_j \operatorname{Hom}(X, f_j) \to \operatorname{Hom}(X, c)$. -/
lemma bijective_sumMap_of_retract {J : Type w} [DecidableEq J] {X Y : C}
    (r : Retract X Y) {f : J → C} (c : Cofan f)
    (hY : Function.Bijective (sumMap Y c)) :
    Function.Bijective (sumMap X c) := by
  let sM := DFinsupp.mapRange.addMonoidHom (fun j ↦ Preadditive.leftComp (f j) r.i)
  let tM := DFinsupp.mapRange.addMonoidHom (fun j ↦ Preadditive.leftComp (f j) r.r)
  have hs : (Preadditive.leftComp c.pt r.i).comp (sumMap Y c) =
      (sumMap X c).comp sM := leftComp_comp_sumMap r.i c
  have ht : (Preadditive.leftComp c.pt r.r).comp (sumMap X c) =
      (sumMap Y c).comp tM := leftComp_comp_sumMap r.r c
  have hstM : sM.comp tM = AddMonoidHom.id _ := dfinsupp_precomp_retract r f
  have hstN : (Preadditive.leftComp c.pt r.i).comp (Preadditive.leftComp c.pt r.r) =
      AddMonoidHom.id _ := leftComp_comp_leftComp_retract r c.pt
  constructor
  · intro z₁ z₂ hz
    have htz : tM z₁ = tM z₂ := by
      apply hY.injective
      calc
        (sumMap Y c) (tM z₁) = Preadditive.leftComp c.pt r.r ((sumMap X c) z₁) :=
          (DFunLike.congr_fun ht z₁).symm
        _ = Preadditive.leftComp c.pt r.r ((sumMap X c) z₂) := congrArg _ hz
        _ = (sumMap Y c) (tM z₂) := DFunLike.congr_fun ht z₂
    have hz' : (sM.comp tM) z₁ = (sM.comp tM) z₂ := by
      simp only [AddMonoidHom.comp_apply, htz]
    rw [hstM] at hz'
    exact hz'
  · intro x
    obtain ⟨z, hz⟩ := hY.surjective (Preadditive.leftComp c.pt r.r x)
    refine ⟨sM z, ?_⟩
    calc
      (sumMap X c) (sM z) = Preadditive.leftComp c.pt r.i ((sumMap Y c) z) :=
        (DFunLike.congr_fun hs z).symm
      _ = Preadditive.leftComp c.pt r.i (Preadditive.leftComp c.pt r.r x) := congrArg _ hz
      _ = x := DFunLike.congr_fun hstN x

omit [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- A retract of a compact object is compact. -/
lemma isCompactAb_of_retract {X Y : C} (r : Retract X Y)
    (hY : IsCompactAb.{w} Y) : IsCompactAb.{w} X := by
  classical
  refine (isCompactAb_iff_bijective_of_isColimit _).2 fun J _ f c hc ↦ ?_
  exact bijective_sumMap_of_retract r c (bijective_sumMap_of_isColimit hY hc)

/-- The compact objects (`IsCompactAb`), as a property of objects. -/
def compactObjectProperty (C : Type u) [Category.{v} C] [Preadditive C] : ObjectProperty C :=
  IsCompactAb.{w}

/-- The objects of `compactObjectProperty C` are the compact ones. -/
theorem compactObjectProperty_iff {C : Type u} [Category.{v} C] [Preadditive C] {X : C} :
    compactObjectProperty.{w} C X ↔ IsCompactAb.{w} X :=
  .rfl

instance : (compactObjectProperty.{w} C).IsClosedUnderIsomorphisms where
  of_iso e hX := isCompactAb_of_iso e hX

instance : (compactObjectProperty.{w} C).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, isCompactAb_of_isZero (isZero_zero _)⟩

instance : (compactObjectProperty.{w} C).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ObjectProperty.IsStableUnderShiftBy.mk
    (fun X hX ↦ isCompactAb_shift X a hX)

instance : (compactObjectProperty.{w} C).IsStableUnderRetracts where
  of_retract r hY := isCompactAb_of_retract r hY

instance : (compactObjectProperty.{w} C).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ ↦ isCompactAb_obj₂ T hT h₁ h₃)

instance : (compactObjectProperty.{w} C).IsTriangulated where

/-- Every object of the triangulated envelope of a compact object is compact. -/
lemma isCompactAb_of_mem_triangEnvelope {G X : C} (hG : IsCompactAb.{w} G)
    (hX : (ObjectProperty.singleton G).triangEnvelope X) : IsCompactAb.{w} X := by
  have hle : (ObjectProperty.singleton G).triangEnvelope ≤ compactObjectProperty.{w} C :=
    (ObjectProperty.triangEnvelope_le_iff _).2 (by
      rw [ObjectProperty.singleton_le_iff]
      exact hG)
  exact hle X hX

end CompactObjectProperty

end


end FourierMukai.WeakApproximability
