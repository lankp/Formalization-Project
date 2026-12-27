/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Triangulated.ConservativeFunctor
public import FourierMukai.ForMathlib.CategoryTheory.Triangulated.VerdierQuotientRoof
public import FourierMukai.ForStacks.CategoryTheory.Triangulated.VerdierQuotientLift

/-!
# Fullness of an exact functor from subcategories and quotients

Let `F : C ⥤ D` be an exact functor of triangulated categories which sends a triangulated
subcategory `A` of `C` into a triangulated subcategory `A'` of `D`.  Suppose that `F` is bijective
on the morphisms from and to the objects of `A`, that the functor `C/A ⥤ D/A'` is full, and that the
objects of `A'` are direct summands of images of objects of `A`.  Then `F` is full.

## Main results

* `CategoryTheory.Functor.exists_map_eq_of_map_comp_eq`: the morphisms `u` such that
  `F(σ) ≫ u` is an image.
* `CategoryTheory.Functor.full_of_full_of_isLocalization_trW`: `F` is full.
* `CategoryTheory.Functor.full_and_faithful_of_full_of_isLocalization_trW`: if `F` sends no nonzero
  object to zero, then it is fully faithful.

## References

* [Lan26m] P. Lank, Lemma 3.4.

## Tags

triangulated functor, Verdier quotient, full functor
-/

public section

namespace CategoryTheory.Functor

open Limits Pretriangulated ObjectProperty

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
  {A : ObjectProperty C} [A.IsTriangulated]

/-- Let `F` be bijective on the morphisms from the objects of `A`, and let `σ` be a morphism with
cone in `A`.  Then every morphism `u` such that `F(σ) ≫ u` is the image of a morphism is itself the
image of a morphism. -/
theorem exists_map_eq_of_map_comp_eq
    (hA : ∀ T, A T → ∀ Y, Function.Bijective (F.map : (T ⟶ Y) → (F.obj T ⟶ F.obj Y)))
    {X X' Y : C} {σ : X' ⟶ X} (hσ : A.trW σ) {v : X' ⟶ Y} {u : F.obj X ⟶ F.obj Y}
    (h : F.map v = F.map σ ≫ u) : ∃ w : X ⟶ Y, F.map w = u := by
  obtain ⟨T, θ, π, hT, hAT⟩ := (A.trW_iff' σ).1 hσ
  have hv : θ ≫ v = 0 := (hA T hAT Y).1 <| by
    have h₀ : θ ≫ σ = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [F.map_comp, h, ← F.map_comp_assoc, h₀, F.map_zero, F.map_zero, zero_comp]
  obtain ⟨w, hw⟩ : ∃ w : X ⟶ Y, v = σ ≫ w := Triangle.yoneda_exact₂ _ hT v hv
  obtain ⟨δ, hδ⟩ : ∃ δ : (F.obj T)⟦(1 : ℤ)⟧ ⟶ F.obj Y,
      F.map w - u = (F.map π ≫ (F.commShiftIso (1 : ℤ)).hom.app T) ≫ δ :=
    Triangle.yoneda_exact₃ _ (F.map_distinguished _ hT) (F.map w - u) <| by
      change F.map σ ≫ (F.map w - u) = 0
      rw [Preadditive.comp_sub, ← h, ← F.map_comp, ← hw, sub_self]
  obtain ⟨d, hd⟩ := (hA _ (A.le_shift 1 T hAT) Y).2 ((F.commShiftIso (1 : ℤ)).hom.app T ≫ δ)
  refine ⟨w - π ≫ d, ?_⟩
  rw [F.map_sub, F.map_comp, hd, ← Category.assoc, ← hδ, sub_sub_cancel]

variable [CategoryTheory.IsTriangulated C] [CategoryTheory.IsTriangulated D]
  {A' : ObjectProperty D} [A'.IsTriangulated] (q : C ⥤ C') [q.IsLocalization A.trW] (q' : D ⥤ D')
  [q'.IsLocalization A'.trW] [Preadditive D'] [q'.Additive] (G : C' ⥤ D') (α : q ⋙ G ≅ F ⋙ q')

include α in
/-- **Lemma 3.4** (`lem:glue`): let `F : C ⥤ D` be an exact functor, and let `A` and `A'` be
triangulated subcategories of `C` and `D`.  Suppose that `F` is bijective on the morphisms from and
to the objects of `A` (i), that a functor `G : C/A ⥤ D/A'` induced by `F` is full (ii), and that the
objects of `A'` are direct summands of objects `F(T)` with `T` in `A` (iii).  Then `F` is full.

Source statement: "Let $\Psi\colon \mathcal{Q} \to \mathcal{D}$ be an exact functor of triangulated
categories. Consider strictly full triangulated subcategories $\mathcal{Q}_0 \subseteq \mathcal{Q}$
and $\mathcal{D}_0 \subseteq \mathcal{D}$ such that $\Psi(\mathcal{Q}_0) \subseteq \mathcal{D}_0$.
Suppose that the following conditions hold: (i) for all $t \in \mathcal{Q}_0$ and $q \in
\mathcal{Q}$, the maps $\operatorname{Hom}(t, q) \to \operatorname{Hom}(\Psi t, \Psi q)$ and
$\operatorname{Hom}(q, t) \to \operatorname{Hom}(\Psi q, \Psi t)$ are bijective; (ii) the functor
$\mathcal{Q}/\mathcal{Q}_0 \to \mathcal{D}/\mathcal{D}_0$ induced by $\Psi$ is full; (iii) the
objects of $\mathcal{D}_0$ are direct summands of objects $\Psi(t)$ with $t \in \mathcal{Q}_0$. Then
$\Psi$ is full."
The induced functor is any `G` with `q ⋙ G ≅ F ⋙ q'`.  The inclusion $\Psi(\mathcal{Q}_0) \subseteq
\mathcal{D}_0$ follows, up to direct summands, from the existence of `G`. -/
@[paper Lan26m "lem:glue"]
theorem full_of_full_of_isLocalization_trW [G.Full]
    (hA : ∀ T, A T → ∀ Y, Function.Bijective (F.map : (T ⟶ Y) → (F.obj T ⟶ F.obj Y)))
    (hA' : ∀ T, A T → ∀ X, Function.Bijective (F.map : (X ⟶ T) → (F.obj X ⟶ F.obj T)))
    (h : A' ≤ (A.map F).retractClosure) : F.Full where
  map_surjective {X Y} u := by
    obtain ⟨φ, hφ⟩ := A.exists_rightFraction_map_eq q
      (G.preimage (α.hom.app X ≫ q'.map u ≫ α.inv.app Y))
    rw [rightFraction_map_eq_iff] at hφ
    have hu : q'.map (F.map φ.s ≫ u - F.map φ.f) = 0 := by
      have h₁ := congrArg (fun m ↦ α.inv.app _ ≫ G.map m ≫ α.hom.app Y) hφ
      have h₂ := α.hom.naturality φ.s
      have h₃ := α.hom.naturality φ.f
      dsimp at h₁ h₂ h₃
      simp only [map_comp, map_preimage, Category.assoc, Iso.inv_hom_id_app, comp_obj,
        Category.comp_id, h₃, Iso.inv_hom_id_app_assoc, reassoc_of% h₂] at h₁
      rw [q'.map_sub, q'.map_comp, h₁, sub_self]
    obtain ⟨K, hK, a, b, hab⟩ := (A'.map_eq_zero_iff_exists_fac q' _).1 hu
    obtain ⟨_, ⟨T, hT, ⟨e⟩⟩, ⟨r⟩⟩ := h K hK
    obtain ⟨a', ha'⟩ := (hA' T hT φ.X').2 (a ≫ r.i ≫ e.inv)
    obtain ⟨b', hb'⟩ := (hA T hT Y).2 (e.hom ≫ r.r ≫ b)
    refine exists_map_eq_of_map_comp_eq hA φ.hs (v := φ.f + a' ≫ b') ?_
    have h₂ : (a ≫ r.i ≫ e.inv) ≫ e.hom ≫ r.r ≫ b = a ≫ b := by simp
    rw [F.map_add, F.map_comp, ha', hb', h₂, hab, add_sub_cancel]

include α in
/-- **Lemma 3.4** (`lem:glue`), the last claim: if in addition `F` sends no nonzero object to zero,
then it is fully faithful.

Source statement: "Moreover, if $\Psi$ kills no nonzero object, then $\Psi$ is fully faithful." -/
@[paper Lan26m "lem:glue" "(faithful)"]
theorem full_and_faithful_of_full_of_isLocalization_trW [G.Full]
    (hA : ∀ T, A T → ∀ Y, Function.Bijective (F.map : (T ⟶ Y) → (F.obj T ⟶ F.obj Y)))
    (hA' : ∀ T, A T → ∀ X, Function.Bijective (F.map : (X ⟶ T) → (F.obj X ⟶ F.obj T)))
    (h : A' ≤ (A.map F).retractClosure) (hF : F.kernel ≤ IsZero) : F.Full ∧ F.Faithful := by
  have := full_of_full_of_isLocalization_trW q q' G α hA hA' h
  have := F.reflectsIsomorphisms_of_kernel_le_isZero hF
  exact ⟨‹F.Full›, F.faithful_of_full_of_reflectsIsomorphisms⟩

end CategoryTheory.Functor
