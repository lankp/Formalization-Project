/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.Tactic.CategoryTheory.Reassoc

/-!
# Tensor products computed on models

Let `D` and `D'` be categories with bifunctors `T` and `T'`, and `L : D ⥤ D'` a functor with a
natural morphism `μ : L(x ⊗ y) ⟶ L(x) ⊗ L(y)`. Let `Q : A ⥤ D` and `Q' : A' ⥤ D'` be functors from
categories of models on which `L`, the bifunctors and `μ` are computed: `L(QK) ≅ Q'(GK)`,
`QK ⊗ QM ≅ Q(t K M)`, and `μ` is the image of a morphism `m : G(t K M) ⟶ t' (GK) (GM)`. Then the
coherence of `μ` for objects `QK` follows from the coherence of `m`.

The example is a derived tensor product, with K-flat complexes as models, and a derived pull-back.

## Main results

* `CategoryTheory.TensorOnModels.associativity`: compatibility with associators.
* `CategoryTheory.TensorOnModels.braiding`: compatibility with symmetries.
* `CategoryTheory.TensorOnModels.transformation`: compatibility with a transformation `L₁ ⟶ L₂`.
* `CategoryTheory.TensorOnModels.comp`: a composite of two such functors is computed on models.
* `CategoryTheory.TensorOnModels.natTrans_ext₂`: transformations are determined on models.
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.TensorOnModels

variable {A A' D D' : Type*} [Category* A] [Category* A'] [Category* D] [Category* D']
  (T : D ⥤ D ⥤ D) (T' : D' ⥤ D' ⥤ D') (L : D ⥤ D')
  (μ : ∀ x y, L.obj ((T.obj x).obj y) ⟶ (T'.obj (L.obj x)).obj (L.obj y))
  (hμl : ∀ {x x'} (g : x ⟶ x') (y), L.map ((T.map g).app y) ≫ μ x' y =
    μ x y ≫ (T'.map (L.map g)).app (L.obj y))
  (hμr : ∀ (x) {y y'} (g : y ⟶ y'), L.map ((T.obj x).map g) ≫ μ x y' =
    μ x y ≫ (T'.obj (L.obj x)).map (L.map g))
  (Q : A ⥤ D) (Q' : A' ⥤ D') (G : A ⥤ A') (φ : ∀ K, L.obj (Q.obj K) ≅ Q'.obj (G.obj K))
  (hφ : ∀ {K M} (g : K ⟶ M), L.map (Q.map g) ≫ (φ M).hom = (φ K).hom ≫ Q'.map (G.map g))
  {t : A → A → A} {t' : A' → A' → A'}
  (c : ∀ K M, (T.obj (Q.obj K)).obj (Q.obj M) ≅ Q.obj (t K M))
  (c' : ∀ K M, (T'.obj (Q'.obj K)).obj (Q'.obj M) ≅ Q'.obj (t' K M))
  (m : ∀ K M, G.obj (t K M) ⟶ t' (G.obj K) (G.obj M))
  (hμ : ∀ K M, μ (Q.obj K) (Q.obj M) ≫ (T'.map (φ K).hom).app _ ≫ (T'.obj _).map (φ M).hom ≫
    (c' _ _).hom = L.map (c K M).hom ≫ (φ _).hom ≫ Q'.map (m K M))

include hμl hμr hφ hμ in
/-- If `m` is compatible with associators `α`, `α'` of the models, then `μ` is compatible with the
associators `a`, `a'`, on the objects `QK`. -/
theorem associativity
    (a : ∀ x y z, (T.obj ((T.obj x).obj y)).obj z ⟶ (T.obj x).obj ((T.obj y).obj z))
    (a' : ∀ x y z, (T'.obj ((T'.obj x).obj y)).obj z ⟶ (T'.obj x).obj ((T'.obj y).obj z))
    (ha' : ∀ {x₁ x₂ y₁ y₂ z₁ z₂} (f : x₁ ⟶ x₂) (g : y₁ ⟶ y₂) (h : z₁ ⟶ z₂),
      (T'.map ((T'.map f).app y₁)).app z₁ ≫ (T'.map ((T'.obj x₂).map g)).app z₁ ≫
        (T'.obj ((T'.obj x₂).obj y₂)).map h ≫ a' x₂ y₂ z₂ = a' x₁ y₁ z₁ ≫ (T'.map f).app _ ≫
          (T'.obj x₂).map ((T'.map g).app z₁) ≫ (T'.obj x₂).map ((T'.obj y₂).map h))
    (α : ∀ K M N, t (t K M) N ⟶ t K (t M N)) (α' : ∀ K M N, t' (t' K M) N ⟶ t' K (t' M N))
    (hα : ∀ K M N, (T.map (c K M).hom).app (Q.obj N) ≫ (c (t K M) N).hom ≫ Q.map (α K M N) =
      a _ _ _ ≫ (T.obj (Q.obj K)).map (c M N).hom ≫ (c K (t M N)).hom)
    (hα' : ∀ K M N, (T'.map (c' K M).hom).app (Q'.obj N) ≫ (c' (t' K M) N).hom ≫ Q'.map (α' K M N) =
      a' _ _ _ ≫ (T'.obj (Q'.obj K)).map (c' M N).hom ≫ (c' K (t' M N)).hom)
    (l : ∀ {K₁ K₂ : A'} (_ : K₁ ⟶ K₂) (M), t' K₁ M ⟶ t' K₂ M)
    (r : ∀ (K : A') {M₁ M₂ : A'} (_ : M₁ ⟶ M₂), t' K M₁ ⟶ t' K M₂)
    (hl : ∀ {K₁ K₂ : A'} (g : K₁ ⟶ K₂) (M),
      (T'.map (Q'.map g)).app (Q'.obj M) ≫ (c' K₂ M).hom = (c' K₁ M).hom ≫ Q'.map (l g M))
    (hr : ∀ (K : A') {M₁ M₂ : A'} (g : M₁ ⟶ M₂),
      (T'.obj (Q'.obj K)).map (Q'.map g) ≫ (c' K M₂).hom = (c' K M₁).hom ≫ Q'.map (r K g))
    (hm : ∀ K M N, G.map (α K M N) ≫ m K (t M N) ≫ r _ (m M N) =
      m (t K M) N ≫ l (m K M) _ ≫ α' _ _ _) (K M N : A) :
    L.map (a (Q.obj K) (Q.obj M) (Q.obj N)) ≫ μ (Q.obj K) ((T.obj (Q.obj M)).obj (Q.obj N)) ≫
        (T'.obj (L.obj (Q.obj K))).map (μ (Q.obj M) (Q.obj N)) =
      μ ((T.obj (Q.obj K)).obj (Q.obj M)) (Q.obj N) ≫
        (T'.map (μ (Q.obj K) (Q.obj M))).app (L.obj (Q.obj N)) ≫
          a' (L.obj (Q.obj K)) (L.obj (Q.obj M)) (L.obj (Q.obj N)) := by
  -- both sides agree after the isomorphism to the model `GK ⊗ (GM ⊗ GN)`
  rw [← cancel_mono ((T'.map (φ K).hom).app _ ≫ (T'.obj _).map ((T'.map (φ M).hom).app _ ≫
    (T'.obj _).map (φ N).hom ≫ (c' _ _).hom) ≫ (c' _ _).hom)]
  trans L.map ((T.map (c K M).hom).app (Q.obj N)) ≫ L.map (c (t K M) N).hom ≫ (φ _).hom ≫
    Q'.map (G.map (α K M N) ≫ m K (t M N) ≫ r _ (m M N))
  · have h₁ := congrArg L.map (hα K M N)
    have h₂ := congrArg (T'.obj (Q'.obj (G.obj K))).map (hμ M N)
    simp only [Functor.map_comp, Category.assoc] at h₁ h₂ ⊢
    rw [← reassoc_of% hφ, reassoc_of% h₁, NatTrans.naturality_assoc, reassoc_of% h₂, hr,
      ← NatTrans.naturality_assoc, ← reassoc_of% hμr, reassoc_of% (hμ K (t M N))]
  · rw [hm]
    have h₁ := congrArg (fun f ↦ (T'.map f).app (L.obj (Q.obj N))) (hμ K M)
    simp only [Functor.map_comp, Category.assoc, NatTrans.comp_app] at h₁ ⊢
    rw [← reassoc_of% ha', ← hα', NatTrans.naturality_assoc, reassoc_of% h₁,
      ← reassoc_of% hμl, ← NatTrans.naturality_assoc, reassoc_of% hl, reassoc_of% (hμ (t K M) N)]

include hφ hμ in
/-- If `m` is compatible with symmetries `β`, `β'` of the models, then `μ` is compatible with the
symmetries `b`, `b'`, on the objects `QK`. -/
theorem braiding (b : ∀ x y, (T.obj x).obj y ⟶ (T.obj y).obj x)
    (b' : ∀ x y, (T'.obj x).obj y ⟶ (T'.obj y).obj x)
    (hb' : ∀ {x₁ x₂ y₁ y₂} (f : x₁ ⟶ x₂) (g : y₁ ⟶ y₂), (T'.map f).app y₁ ≫ (T'.obj x₂).map g ≫
      b' x₂ y₂ = b' x₁ y₁ ≫ (T'.map g).app x₁ ≫ (T'.obj y₂).map f)
    (β : ∀ K M, t K M ⟶ t M K) (β' : ∀ K M, t' K M ⟶ t' M K)
    (hβ : ∀ K M, b _ _ ≫ (c M K).hom = (c K M).hom ≫ Q.map (β K M))
    (hβ' : ∀ K M, b' _ _ ≫ (c' M K).hom = (c' K M).hom ≫ Q'.map (β' K M))
    (hm : ∀ K M, G.map (β K M) ≫ m M K = m K M ≫ β' _ _) (K M : A) :
    L.map (b (Q.obj K) (Q.obj M)) ≫ μ (Q.obj M) (Q.obj K) =
      μ (Q.obj K) (Q.obj M) ≫ b' (L.obj (Q.obj K)) (L.obj (Q.obj M)) := by
  rw [← cancel_mono ((T'.map (φ M).hom).app _ ≫ (T'.obj _).map (φ K).hom ≫ (c' _ _).hom)]
  have h := congrArg L.map (hβ K M)
  simp only [Functor.map_comp, Category.assoc] at h ⊢
  rw [hμ, ← reassoc_of% hb', hβ', reassoc_of% (hμ K M), ← Q'.map_comp, ← hm, reassoc_of% h,
    reassoc_of% hφ, Q'.map_comp]

omit L μ hμl hμr Q' G φ hφ c' m hμ in
/-- Let `θ : L₁ ⟶ L₂` be given on models by `ϑ : G₁K ⟶ G₂K`. If `ϑ` is compatible with `m₁` and
`m₂`, then `θ` is compatible with `μ₁` and `μ₂`, on the objects `QK`. -/
theorem transformation {L₁ L₂ : D ⥤ D'} (θ : L₁ ⟶ L₂) {Q' : A' ⥤ D'} {G₁ G₂ : A ⥤ A'}
    (c' : ∀ K M, (T'.obj (Q'.obj K)).obj (Q'.obj M) ≅ Q'.obj (t' K M))
    (μ₁ : ∀ x y, L₁.obj ((T.obj x).obj y) ⟶ (T'.obj (L₁.obj x)).obj (L₁.obj y))
    (μ₂ : ∀ x y, L₂.obj ((T.obj x).obj y) ⟶ (T'.obj (L₂.obj x)).obj (L₂.obj y))
    (φ₁ : ∀ K, L₁.obj (Q.obj K) ≅ Q'.obj (G₁.obj K)) (φ₂ : ∀ K, L₂.obj (Q.obj K) ≅ Q'.obj
      (G₂.obj K))
    (m₁ : ∀ K M, G₁.obj (t K M) ⟶ t' (G₁.obj K) (G₁.obj M))
    (m₂ : ∀ K M, G₂.obj (t K M) ⟶ t' (G₂.obj K) (G₂.obj M))
    (h₁ : ∀ K M, μ₁ (Q.obj K) (Q.obj M) ≫ (T'.map (φ₁ K).hom).app _ ≫ (T'.obj _).map (φ₁ M).hom ≫
      (c' _ _).hom = L₁.map (c K M).hom ≫ (φ₁ _).hom ≫ Q'.map (m₁ K M))
    (h₂ : ∀ K M, μ₂ (Q.obj K) (Q.obj M) ≫ (T'.map (φ₂ K).hom).app _ ≫ (T'.obj _).map (φ₂ M).hom ≫
      (c' _ _).hom = L₂.map (c K M).hom ≫ (φ₂ _).hom ≫ Q'.map (m₂ K M))
    (ϑ : ∀ K, G₁.obj K ⟶ G₂.obj K)
    (hθ : ∀ K, θ.app (Q.obj K) ≫ (φ₂ K).hom = (φ₁ K).hom ≫ Q'.map (ϑ K))
    (lr : ∀ {K₁ K₂ M₁ M₂ : A'} (_ : K₁ ⟶ K₂) (_ : M₁ ⟶ M₂), t' K₁ M₁ ⟶ t' K₂ M₂)
    (hlr : ∀ {K₁ K₂ M₁ M₂ : A'} (g : K₁ ⟶ K₂) (h : M₁ ⟶ M₂), (T'.map (Q'.map g)).app (Q'.obj M₁) ≫
      (T'.obj (Q'.obj K₂)).map (Q'.map h) ≫ (c' K₂ M₂).hom = (c' K₁ M₁).hom ≫ Q'.map (lr g h))
    (hm : ∀ K M, ϑ (t K M) ≫ m₂ K M = m₁ K M ≫ lr (ϑ K) (ϑ M)) (K M : A) :
    θ.app ((T.obj (Q.obj K)).obj (Q.obj M)) ≫ μ₂ (Q.obj K) (Q.obj M) =
      μ₁ (Q.obj K) (Q.obj M) ≫ (T'.map (θ.app (Q.obj K))).app (L₁.obj (Q.obj M)) ≫
        (T'.obj (L₂.obj (Q.obj K))).map (θ.app (Q.obj M)) := by
  rw [← cancel_mono ((T'.map (φ₂ K).hom).app _ ≫ (T'.obj _).map (φ₂ M).hom ≫ (c' _ _).hom)]
  have e : (T'.map (θ.app (Q.obj K))).app (L₁.obj (Q.obj M)) ≫ (T'.obj _).map (θ.app (Q.obj M)) ≫
      (T'.map (φ₂ K).hom).app _ ≫ (T'.obj _).map (φ₂ M).hom ≫ (c' _ _).hom =
      (T'.map (φ₁ K).hom).app _ ≫ (T'.obj _).map (φ₁ M).hom ≫ (c' _ _).hom ≫
        Q'.map (lr (ϑ K) (ϑ M)) := by
    rw [NatTrans.naturality_assoc, ← Functor.map_comp_assoc, hθ, ← NatTrans.comp_app_assoc,
      ← T'.map_comp, hθ, ← hlr]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc]
  simp only [Category.assoc]
  rw [h₂, e, reassoc_of% (h₁ K M), ← θ.naturality_assoc, reassoc_of% hθ, ← Q'.map_comp, hm,
    Q'.map_comp]

omit L μ hμl hμr Q G φ hφ c c' m hμ T' T Q' in
/-- If `μ₁` and `μ₂` are given on models by `m₁` and `m₂`, then the composite
`L₂L₁(x ⊗ y) ⟶ L₂L₁(x) ⊗ L₂L₁(y)` is given on models by `G₂(m₁)` followed by `m₂`. -/
theorem comp {A₁ A₂ A₃ D₁ D₂ D₃ : Type*} [Category* A₁] [Category* A₂] [Category* A₃] [Category* D₁]
    [Category* D₂] [Category* D₃] {T₁ : D₁ ⥤ D₁ ⥤ D₁} {T₂ : D₂ ⥤ D₂ ⥤ D₂} {T₃ : D₃ ⥤ D₃ ⥤ D₃}
    {L₁ : D₁ ⥤ D₂} {L₂ : D₂ ⥤ D₃} {Q₁ : A₁ ⥤ D₁} {Q₂ : A₂ ⥤ D₂} {Q₃ : A₃ ⥤ D₃} {G₁ : A₁ ⥤ A₂}
    {G₂ : A₂ ⥤ A₃} {t₁ : A₁ → A₁ → A₁} {t₂ : A₂ → A₂ → A₂} {t₃ : A₃ → A₃ → A₃}
    {c₁ : ∀ K M, (T₁.obj (Q₁.obj K)).obj (Q₁.obj M) ≅ Q₁.obj (t₁ K M)}
    {c₂ : ∀ K M, (T₂.obj (Q₂.obj K)).obj (Q₂.obj M) ≅ Q₂.obj (t₂ K M)}
    {c₃ : ∀ K M, (T₃.obj (Q₃.obj K)).obj (Q₃.obj M) ≅ Q₃.obj (t₃ K M)}
    {μ₁ : ∀ x y, L₁.obj ((T₁.obj x).obj y) ⟶ (T₂.obj (L₁.obj x)).obj (L₁.obj y)}
    {μ₂ : ∀ x y, L₂.obj ((T₂.obj x).obj y) ⟶ (T₃.obj (L₂.obj x)).obj (L₂.obj y)}
    {φ₁ : ∀ K, L₁.obj (Q₁.obj K) ≅ Q₂.obj (G₁.obj K)} {φ₂ : ∀ K, L₂.obj (Q₂.obj K) ≅ Q₃.obj
      (G₂.obj K)}
    {m₁ : ∀ K M, G₁.obj (t₁ K M) ⟶ t₂ (G₁.obj K) (G₁.obj M)}
    {m₂ : ∀ K M, G₂.obj (t₂ K M) ⟶ t₃ (G₂.obj K) (G₂.obj M)}
    (hφ₂ : ∀ {K M} (g : K ⟶ M), L₂.map (Q₂.map g) ≫ (φ₂ M).hom = (φ₂ K).hom ≫ Q₃.map (G₂.map g))
    (hμ₂ : ∀ {x x' y y'} (f : x ⟶ x') (g : y ⟶ y'),
      L₂.map ((T₂.map f).app y ≫ (T₂.obj x').map g) ≫ μ₂ x' y' =
        μ₂ x y ≫ (T₃.map (L₂.map f)).app (L₂.obj y) ≫ (T₃.obj (L₂.obj x')).map (L₂.map g))
    (h₁ : ∀ K M, μ₁ (Q₁.obj K) (Q₁.obj M) ≫ (T₂.map (φ₁ K).hom).app _ ≫ (T₂.obj _).map (φ₁ M).hom ≫
      (c₂ _ _).hom = L₁.map (c₁ K M).hom ≫ (φ₁ _).hom ≫ Q₂.map (m₁ K M))
    (h₂ : ∀ K M, μ₂ (Q₂.obj K) (Q₂.obj M) ≫ (T₃.map (φ₂ K).hom).app _ ≫ (T₃.obj _).map (φ₂ M).hom ≫
      (c₃ _ _).hom = L₂.map (c₂ K M).hom ≫ (φ₂ _).hom ≫ Q₃.map (m₂ K M)) (K M : A₁) :
    (L₂.map (μ₁ (Q₁.obj K) (Q₁.obj M)) ≫ μ₂ _ _) ≫
        (T₃.map (L₂.map (φ₁ K).hom ≫ (φ₂ _).hom)).app _ ≫
          (T₃.obj _).map (L₂.map (φ₁ M).hom ≫ (φ₂ _).hom) ≫ (c₃ _ _).hom =
      (L₂.map (L₁.map (c₁ K M).hom)) ≫ (L₂.map (φ₁ _).hom ≫ (φ₂ _).hom) ≫
        Q₃.map (G₂.map (m₁ K M) ≫ m₂ _ _) := by
  have e₁ := congrArg L₂.map (h₁ K M)
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc] at e₁ hμ₂ ⊢
  rw [← NatTrans.naturality_assoc, ← reassoc_of% hμ₂, h₂, reassoc_of% e₁, reassoc_of% hφ₂]

include hμl hμr in
omit Q Q' G φ hφ c c' m hμ in
/-- The compatibility of `μ` with symmetries passes to isomorphic objects. -/
theorem braiding_of_iso (b : ∀ x y, (T.obj x).obj y ⟶ (T.obj y).obj x)
    (b' : ∀ x y, (T'.obj x).obj y ⟶ (T'.obj y).obj x)
    (hb : ∀ {x₁ x₂ y₁ y₂} (f : x₁ ⟶ x₂) (g : y₁ ⟶ y₂), (T.map f).app y₁ ≫ (T.obj x₂).map g ≫
      b x₂ y₂ = b x₁ y₁ ≫ (T.map g).app x₁ ≫ (T.obj y₂).map f)
    (hb' : ∀ {x₁ x₂ y₁ y₂} (f : x₁ ⟶ x₂) (g : y₁ ⟶ y₂), (T'.map f).app y₁ ≫ (T'.obj x₂).map g ≫
      b' x₂ y₂ = b' x₁ y₁ ≫ (T'.map g).app x₁ ≫ (T'.obj y₂).map f)
    {x x' y y' : D} (e : x ≅ x') (e' : y ≅ y')
    (h : L.map (b x y) ≫ μ y x = μ x y ≫ b' (L.obj x) (L.obj y)) :
    L.map (b x' y') ≫ μ y' x' = μ x' y' ≫ b' (L.obj x') (L.obj y') := by
  have hμ : ∀ {x x' y y'} (f : x ⟶ x') (g : y ⟶ y'),
      L.map ((T.map f).app y ≫ (T.obj x').map g) ≫ μ x' y' =
        μ x y ≫ (T'.map (L.map f)).app (L.obj y) ≫ (T'.obj (L.obj x')).map (L.map g) := by
    intro x x' y y' f g
    rw [Functor.map_comp, Category.assoc, hμr, reassoc_of% hμl]
  rw [← cancel_epi (L.map ((T.map e.hom).app y ≫ (T.obj x').map e'.hom)), ← L.map_comp_assoc,
    Category.assoc, hb, L.map_comp, Category.assoc, hμ, reassoc_of% h, reassoc_of% hμ, hb']

/-- Two natural transformations of functors on `D × D` are equal if they are equal on the pairs
`(QK, QM)`, for an essentially surjective functor `Q`. -/
theorem natTrans_ext₂ {A D D' : Type*} [Category* A] [Category* D] [Category* D'] (Q : A ⥤ D)
    [Q.EssSurj] {F F' : D × D ⥤ D'} (α β : F ⟶ F')
    (h : ∀ K M, α.app (Q.obj K, Q.obj M) = β.app (Q.obj K, Q.obj M)) : α = β := by
  ext ⟨x, y⟩
  rw [← cancel_epi (F.mapIso ((Q.objObjPreimageIso x).prod (Q.objObjPreimageIso y))).hom,
    Functor.mapIso_hom, α.naturality, β.naturality, h]

end CategoryTheory.TensorOnModels

end
