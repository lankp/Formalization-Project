/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Cohomology of left derived functors and shifts

Let `G` be an additive functor of abelian categories and `LF` a functor of the derived categories
with a natural map $\gamma \colon LF(P) \to G(P)$ for complexes `P`, as for the left derived
functor of `G`.  If $\gamma$ is compatible with shifts, then so are natural maps
$G(H^m(M)) \to H^m(LF(M))$ which are given on complexes by maps $G(H^m(P)) \to H^m(G(P))$
compatible with shifts.

## Main results

* `DerivedCategory.map_commShiftIso_comp_shiftIso_comp_factors`: the isomorphisms
  $H^a(K[n]) \cong H^{n + a}(K)$ of the derived category on complexes.
* `CategoryTheory.Functor.commShift_leftDerivedCounit`: compatibility of $\gamma$ with shifts, from
  the one on the homotopy category.
* `CategoryTheory.Functor.map_shiftIso_comp_of_factors`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (3).
-/

public section

open CategoryTheory

namespace DerivedCategory

private theorem comp_eq_of_eq_id {C : Type*} [Category C] {X₁ X₂ X₃ X₄ X₅ : C} {x : X₁ ⟶ X₂}
    {y : X₂ ⟶ X₃} {f : X₃ ⟶ X₄} {p : X₁ ⟶ X₅} {i : X₅ ⟶ X₅} {z : X₅ ⟶ X₄} {q : X₄ ⟶ X₃}
    (h : x ≫ y = p ≫ (i ≫ z) ≫ q) (hi : i = 𝟙 _) (hq : q ≫ f = 𝟙 _) :
    x ≫ y ≫ f = p ≫ z := by
  rw [reassoc_of% h, hi, hq, Category.id_comp, Category.comp_id]

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

/-- The isomorphism of $H^a(K[n])$ with $H^{n + a}(K)$ in the derived category is, for a complex
`K`, the one for complexes. -/
theorem map_commShiftIso_comp_shiftIso_comp_factors (P : CochainComplex A ℤ) {n a a' : ℤ}
    (h : n + a = a') :
    (homologyFunctor A a).map ((Q.commShiftIso n).hom.app P) ≫
      ((homologyFunctor A 0).shiftIso n a a' h).hom.app (Q.obj P) ≫
        (homologyFunctorFactors A a').hom.app P =
      (homologyFunctorFactors A a).hom.app (P⟦n⟧) ≫
        ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso
          n a a' h).hom.app P := by
  have h1 := shiftMap_homologyFunctor_map_Q (K := P⟦n⟧) (L := P) (n := n) (𝟙 _) a a' h
  have h3 := (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) a).map_id (P⟦n⟧)
  simp only [Functor.shiftMap, ShiftedHom.map, Q.map_id, Category.id_comp] at h1
  exact comp_eq_of_eq_id h1 h3 ((homologyFunctorFactors A a').inv_hom_id_app P)

end DerivedCategory

namespace CategoryTheory.Functor

section Diagrams

/-- The diagram of `CategoryTheory.Functor.commShift_leftDerivedCounit`. -/
private theorem comp_eq_of_squares {C : Type*} [Category C] {A A₁ A₂ B₁ B₂ B₃ C₁ C₂ C₃ D₁ D₂ D₃
    E₁ E₂ T₁ T₂ T₃ T₄ : C} {p₁ : A ⟶ A₁} {p₂ : A₁ ⟶ A₂} {s₁ : A₂ ⟶ T₁} {t₁ : A ⟶ B₁}
    {q₁ : B₁ ⟶ B₂} {q₂ : B₂ ⟶ B₃} {q₃ : B₃ ⟶ T₁} {s₂ : T₁ ⟶ T₂} {t₂ : B₁ ⟶ C₁} {r₁ : C₁ ⟶ C₂}
    {r₂ : C₂ ⟶ C₃} {r₃ : C₃ ⟶ T₂} {s₃ : T₂ ⟶ T₃} {t₃ : C₁ ⟶ D₁} {u₁ : D₁ ⟶ D₂} {u₂ : D₂ ⟶ D₃}
    {u₃ : D₃ ⟶ T₃} {s₄ : T₃ ⟶ T₄} {t₄ : D₁ ⟶ E₁} {v₁ : E₁ ⟶ E₂} {v₂ : E₂ ⟶ T₄}
    (h₁ : p₁ ≫ p₂ ≫ s₁ = t₁ ≫ q₁ ≫ q₂ ≫ q₃)
    (h₂ : q₁ ≫ q₂ ≫ q₃ ≫ s₂ = t₂ ≫ r₁ ≫ r₂ ≫ r₃) (h₃ : r₁ ≫ r₂ ≫ r₃ ≫ s₃ = t₃ ≫ u₁ ≫ u₂ ≫ u₃)
    (h₄ : u₁ ≫ u₂ ≫ u₃ ≫ s₄ = t₄ ≫ v₁ ≫ v₂) :
    p₁ ≫ p₂ ≫ s₁ ≫ s₂ ≫ s₃ ≫ s₄ = t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ v₁ ≫ v₂ := by
  have h₁' := h₁ =≫ s₂
  have h₂' := h₂ =≫ s₃
  have h₃' := h₃ =≫ s₄
  simp only [Category.assoc] at h₁' h₂' h₃'
  rw [reassoc_of% h₁', reassoc_of% h₂', h₃', h₄]

/-- The diagram of `CategoryTheory.Functor.map_shiftIso_comp_of_factors`. -/
private theorem comp_eq_of_shift {B : Type*} [Category B]
    {A₀ A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ C₁ C₂ C₃ C₄ C₅ C₆ : B}
    {k : A₀ ⟶ A₁} {x : A₁ ⟶ A₂} {t' : A₂ ⟶ A₃} {m' : A₃ ⟶ A₄} {f' : A₄ ⟶ A₅} {gf' : A₂ ⟶ B₁}
    {gf : A₀ ⟶ B₂} {gz : B₂ ⟶ B₁} {cmp' : B₁ ⟶ A₅} {cmp : B₂ ⟶ B₃} {hc₁ : B₃ ⟶ B₄} {z₂ : B₄ ⟶ A₅}
    {t : A₁ ⟶ C₁} {c₁ : C₁ ⟶ C₂} {z : C₂ ⟶ A₃} {t₂ : A₀ ⟶ C₃} {k₂ : C₃ ⟶ C₁} {mm : C₂ ⟶ C₄}
    {z₃ : C₄ ⟶ A₄} {m₂ : C₃ ⟶ C₅} {q₁ : C₅ ⟶ C₆} {q₂ : C₆ ⟶ C₄} {f₂ : C₆ ⟶ B₄} {f₃ : C₅ ⟶ B₃}
    (hk : Epi k) (hm : Mono (m' ≫ f')) (s₁ : k ≫ x ≫ gf' = gf ≫ gz) (e₁ : t' ≫ m' ≫ f' = gf' ≫ cmp')
    (hc : gz ≫ cmp' = cmp ≫ hc₁ ≫ z₂) (n₁ : k ≫ t = t₂ ≫ k₂) (n₂ : mm ≫ z₃ = z ≫ m')
    (b : k₂ ≫ c₁ ≫ mm = m₂ ≫ q₁ ≫ q₂) (s₂ : q₂ ≫ z₃ ≫ f' = f₂ ≫ z₂) (n₃ : q₁ ≫ f₂ = f₃ ≫ hc₁)
    (e₂ : t₂ ≫ m₂ ≫ f₃ = gf ≫ cmp) : x ≫ t' = t ≫ c₁ ≫ z := by
  rw [← cancel_epi k, ← cancel_mono (m' ≫ f')]
  simp only [Category.assoc]
  rw [e₁, reassoc_of% s₁, hc, reassoc_of% n₁, ← reassoc_of% n₂, reassoc_of% b, s₂, reassoc_of% n₃,
    reassoc_of% e₂]

end Diagrams

/-- A natural map $LF(P) \to G(P)$ on complexes is compatible with shifts if it comes from such a
map on the homotopy category. -/
theorem commShift_leftDerivedCounit {A B : Type*} [Category A]
    [Category B] [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (G : A ⥤ B)
    [G.Additive] (LF : DerivedCategory A ⥤ DerivedCategory B) [LF.CommShift ℤ]
    (α : DerivedCategory.Qh ⋙ LF ⟶ G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (hα : NatTrans.CommShift α ℤ) : NatTrans.CommShift
      (Functor.whiskerRight (DerivedCategory.quotientCompQhIso A).inv LF ≫
        Functor.whiskerLeft (HomotopyCategory.quotient A (ComplexShape.up ℤ)) α ≫
        Functor.whiskerRight (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom
          DerivedCategory.Qh ≫
        Functor.whiskerLeft (G.mapHomologicalComplex (ComplexShape.up ℤ))
          (DerivedCategory.quotientCompQhIso B).hom) ℤ := by
  have h1 : NatTrans.CommShift (Functor.whiskerRight (DerivedCategory.quotientCompQhIso A).inv LF)
    ℤ := inferInstance
  have h2 : NatTrans.CommShift (Functor.whiskerLeft
    (HomotopyCategory.quotient A (ComplexShape.up ℤ)) α) ℤ := inferInstance
  have h3 : NatTrans.CommShift (Functor.whiskerRight
    (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom (DerivedCategory.Qh (C := B))) ℤ :=
    inferInstance
  have h4 : NatTrans.CommShift (Functor.whiskerLeft (G.mapHomologicalComplex (ComplexShape.up ℤ))
          (DerivedCategory.quotientCompQhIso B).hom) ℤ := inferInstance
  constructor
  intro a
  ext P
  have e1 := NatTrans.shift_app_comm (Functor.whiskerRight
    (DerivedCategory.quotientCompQhIso A).inv LF) a P
  have e2 := NatTrans.shift_app_comm (Functor.whiskerLeft
    (HomotopyCategory.quotient A (ComplexShape.up ℤ)) α) a P
  have e3 := NatTrans.shift_app_comm (Functor.whiskerRight
    (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom (DerivedCategory.Qh (C := B))) a P
  have e4 := NatTrans.shift_app_comm (Functor.whiskerLeft
    (G.mapHomologicalComplex (ComplexShape.up ℤ)) (DerivedCategory.quotientCompQhIso B).hom) a P
  simp only [Functor.commShiftIso_comp_hom_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    NatTrans.comp_app, Functor.comp_map, Functor.map_comp, Category.assoc, Functor.comp_obj]
      at e1 e2 e3 e4 ⊢
  exact comp_eq_of_squares e1 e2 e3 e4

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {G : A ⥤ B} [G.Additive] {LF : DerivedCategory A ⥤ DerivedCategory B}
  [LF.CommShift ℤ] {γ : DerivedCategory.Q ⋙ LF ⟶
    G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q} (hγ : NatTrans.CommShift γ ℤ)
  {c : ∀ m : ℤ, HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) m ⋙ G ⟶
      G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) m}
  {τ : ∀ m : ℤ, DerivedCategory.homologyFunctor A m ⋙ G ⟶ LF ⋙ DerivedCategory.homologyFunctor B m}
  (hτ : ∀ m P, (τ m).app (DerivedCategory.Q.obj P) ≫
        (DerivedCategory.homologyFunctor B m).map (γ.app P) ≫
          (DerivedCategory.homologyFunctorFactors B m).hom.app _ =
      G.map ((DerivedCategory.homologyFunctorFactors A m).hom.app P) ≫ (c m).app P)

include hγ hτ

/-- Let $\tau_m \colon G(H^m(M)) \to H^m(LF(M))$ be natural maps which on complexes are given by
$c_m \colon G(H^m(P)) \to H^m(G(P))$ and $\gamma \colon LF(P) \to G(P)$.  If $\gamma$ is an
isomorphism for the complex `P` and `c` is compatible with the shift of `P`, then $\tau$ is
compatible with the shift of the object `P` of the derived category. -/
theorem map_shiftIso_comp_of_factors (P : CochainComplex A ℤ) [IsIso (γ.app P)] {n a a' : ℤ}
    (h : n + a = a')
    (hc : G.map (((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso
        n a a' h).hom.app P) ≫ (c a').app P = (c a).app (P⟦n⟧) ≫
      (HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) a).map
        (((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app P) ≫
      ((HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) 0).shiftIso n a a' h).hom.app
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) :
    G.map (((DerivedCategory.homologyFunctor A 0).shiftIso n a a' h).hom.app
        (DerivedCategory.Q.obj P)) ≫ (τ a').app (DerivedCategory.Q.obj P) =
      (τ a).app ((DerivedCategory.Q.obj P)⟦n⟧) ≫
        (DerivedCategory.homologyFunctor B a).map ((LF.commShiftIso n).hom.app _) ≫
          ((DerivedCategory.homologyFunctor B 0).shiftIso n a a' h).hom.app _ := by
  have s1 := DerivedCategory.map_commShiftIso_comp_shiftIso_comp_factors P h
  have s2 := DerivedCategory.map_commShiftIso_comp_shiftIso_comp_factors
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) h
  have b := NatTrans.shift_app_comm γ n P
  have t1 := hτ a' P
  have t2 := hτ a (P⟦n⟧)
  have hm : Mono ((DerivedCategory.homologyFunctor B a').map (γ.app P) ≫
    (DerivedCategory.homologyFunctorFactors B a').hom.app _) := inferInstance
  have hk : Epi (G.map ((DerivedCategory.homologyFunctor A a).map
    ((DerivedCategory.Q.commShiftIso n).hom.app P))) := inferInstance
  refine comp_eq_of_shift (hk := hk) (hm := hm)
    ((congrArg _ (G.map_comp _ _).symm).trans ((G.map_comp _ _).symm.trans
      ((G.congr_map s1).trans (G.map_comp _ _)))) t1 hc ((τ a).naturality _)
    (((DerivedCategory.homologyFunctor B 0).shiftIso n a a' h).hom.naturality (γ.app P))
    ?_ s2 ((DerivedCategory.homologyFunctorFactors B a).hom.naturality _) t2
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app, Category.assoc] at b
  let H := DerivedCategory.homologyFunctor B a
  exact ((congrArg _ (H.map_comp _ _).symm).trans (H.map_comp _ _).symm).trans
    ((H.congr_map b).trans ((H.map_comp _ _).trans (congrArg _ (H.map_comp _ _))))

end CategoryTheory.Functor
