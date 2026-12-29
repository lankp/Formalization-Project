/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Functor.Currying

/-!
# The composite of base change, projection formula and associativity

Let `T₁`, `T₂` and `T` be bifunctors on categories `C₁`, `C₂` and `D`, thought of as tensor
products, and consider functors

* `P : C₁ ⥤ C₃` and `Q : C₃ ⥤ C₂`, thought of as a direct image and an inverse image;
* `p : C₁ ⥤ D`, `p' : C₂ ⥤ D` and `q : D ⥤ C₂`, thought of as the inverse images along the two
  projections of a fibre product and the direct image along the second projection.

A base change transformation `b : P ⋙ Q ⟶ p ⋙ q`, a projection formula `π`, a compatibility `μ` of
`p` with the tensor products and an associator `α` give the composite
`T₂(QP(T₁(K, E)), B) ⟶ q(T(p(K), T(p(E), p'(B))))`. It is natural in the three variables, and an
isomorphism when the four transformations are isomorphisms at the objects involved.

## Main definitions

* `CategoryTheory.Functor.tensorComparison`: the composite.

## Main results

* `CategoryTheory.Functor.isIso_tensorComparison`: it is an isomorphism when its factors are.
* `CategoryTheory.Functor.tensorComparison_naturality_left`, `…_middle`, `…_right`: naturality.
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.Functor

variable {C₁ C₂ C₃ D : Type*} [Category C₁] [Category C₂] [Category C₃] [Category D]
  {T₁ : C₁ ⥤ C₁ ⥤ C₁} {T₂ : C₂ ⥤ C₂ ⥤ C₂} {T : D ⥤ D ⥤ D}
  {P : C₁ ⥤ C₃} {Q : C₃ ⥤ C₂} {p : C₁ ⥤ D} {q : D ⥤ C₂} {p' : C₂ ⥤ D}
  (b : P ⋙ Q ⟶ p ⋙ q)
  (π : ∀ A B, (T₂.obj (q.obj A)).obj B ⟶ q.obj ((T.obj A).obj (p'.obj B)))
  (μ : uncurry.obj T₁ ⋙ p ⟶ p.prod p ⋙ uncurry.obj T)
  (α : ∀ A₁ A₂ A₃, (T.obj ((T.obj A₁).obj A₂)).obj A₃ ⟶ (T.obj A₁).obj ((T.obj A₂).obj A₃))

/-- The composite `T₂(QP(T₁(K, E)), B) ⟶ q(T(p(K), T(p(E), p'(B))))` of base change, the projection
formula, the compatibility of `p` with the tensor products and the associator. -/
def tensorComparison (K E : C₁) (B : C₂) :
    (T₂.obj (Q.obj (P.obj ((T₁.obj K).obj E)))).obj B ⟶
      q.obj ((T.obj (p.obj K)).obj ((T.obj (p.obj E)).obj (p'.obj B))) :=
  (T₂.map (b.app ((T₁.obj K).obj E))).app B ≫ π (p.obj ((T₁.obj K).obj E)) B ≫
    q.map ((T.map (μ.app (K, E))).app (p'.obj B)) ≫
      q.map (α (p.obj K) (p.obj E) (p'.obj B))

/-- The composite `tensorComparison` is an isomorphism when its four factors are. -/
theorem isIso_tensorComparison (K E : C₁) (B : C₂) (hb : IsIso (b.app ((T₁.obj K).obj E)))
    (hπ : IsIso (π (p.obj ((T₁.obj K).obj E)) B)) (hμ : IsIso (μ.app (K, E)))
    (hα : IsIso (α (p.obj K) (p.obj E) (p'.obj B))) : IsIso (tensorComparison b π μ α K E B) := by
  unfold tensorComparison
  infer_instance

variable {b π μ α}
  (hπ : ∀ {A A' : D} (x : A ⟶ A') (B : C₂), (T₂.map (q.map x)).app B ≫ π A' B =
    π A B ≫ q.map ((T.map x).app (p'.obj B)))
  (hπ' : ∀ (A : D) {B B' : C₂} (y : B ⟶ B'), (T₂.obj (q.obj A)).map y ≫ π A B' =
    π A B ≫ q.map ((T.obj A).map (p'.map y)))
  (hα₁ : ∀ {A₁ A₁' : D} (x : A₁ ⟶ A₁') (A₂ A₃ : D),
    (T.map ((T.map x).app A₂)).app A₃ ≫ α A₁' A₂ A₃ =
      α A₁ A₂ A₃ ≫ (T.map x).app ((T.obj A₂).obj A₃))
  (hα₂ : ∀ (A₁ : D) {A₂ A₂' : D} (x : A₂ ⟶ A₂') (A₃ : D),
    (T.map ((T.obj A₁).map x)).app A₃ ≫ α A₁ A₂' A₃ =
      α A₁ A₂ A₃ ≫ (T.obj A₁).map ((T.map x).app A₃))
  (hα₃ : ∀ (A₁ A₂ : D) {A₃ A₃' : D} (x : A₃ ⟶ A₃'),
    (T.obj ((T.obj A₁).obj A₂)).map x ≫ α A₁ A₂ A₃' =
      α A₁ A₂ A₃ ≫ (T.obj A₁).map ((T.obj A₂).map x))

include hπ in
/-- Base change followed by the projection formula is natural in the object of `C₁`. -/
theorem map_comp_baseChange {M M' : C₁} (x : M ⟶ M') (B : C₂) {Z : C₂}
    (r : q.obj ((T.obj (p.obj M')).obj (p'.obj B)) ⟶ Z) :
    (T₂.map (Q.map (P.map x))).app B ≫ (T₂.map (b.app M')).app B ≫ π (p.obj M') B ≫ r =
      (T₂.map (b.app M)).app B ≫ π (p.obj M) B ≫ q.map ((T.map (p.map x)).app (p'.obj B)) ≫ r := by
  have h : (T₂.map (Q.map (P.map x))).app B ≫ (T₂.map (b.app M')).app B =
      (T₂.map (b.app M)).app B ≫ (T₂.map (q.map (p.map x))).app B := by
    simpa using congrArg (fun y ↦ (T₂.map y).app B) (b.naturality x)
  rw [reassoc_of% h, reassoc_of% (hπ (p.map x) B)]

include hπ hα₁ in
/-- The composite `tensorComparison` is natural in `K`. -/
theorem tensorComparison_naturality_left {K K' : C₁} (a : K ⟶ K') (E : C₁) (B : C₂) :
    (T₂.map (Q.map (P.map ((T₁.map a).app E)))).app B ≫ tensorComparison b π μ α K' E B =
      tensorComparison b π μ α K E B ≫
        q.map ((T.map (p.map a)).app ((T.obj (p.obj E)).obj (p'.obj B))) := by
  have h : p.map ((T₁.map a).app E) ≫ μ.app (K', E) =
      μ.app (K, E) ≫ (T.map (p.map a)).app (p.obj E) := by
    simpa using μ.naturality (X := (K, E)) (Y := (K', E)) (a, 𝟙 E)
  have h' := congrArg (fun x ↦ q.map ((T.map x).app (p'.obj B))) h
  simp only [Functor.map_comp, NatTrans.comp_app] at h'
  have hα := congrArg q.map (hα₁ (p.map a) (p.obj E) (p'.obj B))
  rw [q.map_comp, q.map_comp] at hα
  simp only [tensorComparison, Category.assoc]
  rw [map_comp_baseChange hπ, reassoc_of% h', hα]

include hπ hα₂ in
/-- The composite `tensorComparison` is natural in `E`. -/
theorem tensorComparison_naturality_middle (K : C₁) {E E' : C₁} (a : E ⟶ E') (B : C₂) :
    (T₂.map (Q.map (P.map ((T₁.obj K).map a)))).app B ≫ tensorComparison b π μ α K E' B =
      tensorComparison b π μ α K E B ≫
        q.map ((T.obj (p.obj K)).map ((T.map (p.map a)).app (p'.obj B))) := by
  have h : p.map ((T₁.obj K).map a) ≫ μ.app (K, E') =
      μ.app (K, E) ≫ (T.obj (p.obj K)).map (p.map a) := by
    simpa using μ.naturality (X := (K, E)) (Y := (K, E')) (𝟙 K, a)
  have h' := congrArg (fun x ↦ q.map ((T.map x).app (p'.obj B))) h
  simp only [Functor.map_comp, NatTrans.comp_app] at h'
  have hα := congrArg q.map (hα₂ (p.obj K) (p.map a) (p'.obj B))
  rw [q.map_comp, q.map_comp] at hα
  simp only [tensorComparison, Category.assoc]
  rw [map_comp_baseChange hπ, reassoc_of% h', hα]

include hπ' hα₃ in
/-- The composite `tensorComparison` is natural in `B`. -/
theorem tensorComparison_naturality_right (K E : C₁) {B B' : C₂} (y : B ⟶ B') :
    (T₂.obj (Q.obj (P.obj ((T₁.obj K).obj E)))).map y ≫ tensorComparison b π μ α K E B' =
      tensorComparison b π μ α K E B ≫
        q.map ((T.obj (p.obj K)).map ((T.obj (p.obj E)).map (p'.map y))) := by
  have hb : (T₂.obj (Q.obj (P.obj ((T₁.obj K).obj E)))).map y ≫
      (T₂.map (b.app ((T₁.obj K).obj E))).app B' = (T₂.map (b.app ((T₁.obj K).obj E))).app B ≫
        (T₂.obj (q.obj (p.obj ((T₁.obj K).obj E)))).map y :=
    (T₂.map (b.app ((T₁.obj K).obj E))).naturality y
  have hμ := congrArg q.map ((T.map (μ.app (K, E))).naturality (p'.map y))
  have hα := congrArg q.map (hα₃ (p.obj K) (p.obj E) (p'.map y))
  rw [q.map_comp, q.map_comp] at hα hμ
  simp only [tensorComparison, Category.assoc]
  rw [reassoc_of% hb, reassoc_of% (hπ' _ y), ← hα]
  exact congrArg (_ ≫ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hμ).trans (Category.assoc _ _ _)))

end CategoryTheory.Functor
