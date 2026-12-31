/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualExactPairing
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.CokernelHypersurface
public import SchemeTheory.Schemes.Modules.DoubleDualPullback
public import SchemeTheory.Schemes.Modules.IncidenceMorphism

/-!
# The two descriptions of the incidence hypersurface

Let $\theta \colon F \to E$ be a morphism of finite locally free modules on $X$, let
$q \colon A \to X$ and $r \colon B \to X$ be schemes over $X$, and $t_1 \colon q^*F^\vee \to L_1$
and $t_2 \colon r^*E \to L_2$ morphisms to finite locally free modules. They give the sections
$s_1 \colon L_1^\vee \to q^*F \to q^*E$ and $s_2 \colon L_2^\vee \to r^*E^\vee \to r^*F^\vee$. On
$A \times_X B$ the pairing of $s_1$ with $t_2$ and that of $s_2$ with $t_1$ have the same zeros.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.leftSection`: the section $s_1$.
* `AlgebraicGeometry.Scheme.Modules.rightSection`: the section $s_2$.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullback_map_dualQuotient`
* `AlgebraicGeometry.Scheme.Modules.pullbackPairing_leftSection_eq_zero_iff`

## References

* [JL22] Q. Jiang, N. C. Leung, *Derived categories of projectivizations and flops*, Theorem 3.1
-/

public noncomputable section

open DCAG CategoryTheory Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry.ReflexiveModules DCAG.RelativeProj
open DCAG.FundamentalGroup (pullbackDualSheafIso)

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The pullback of a finite locally free module is finite locally free. -/
theorem isFiniteLocallyFree_pullback_obj {T X : Scheme.{u}} (g : T ⟶ X) (M : X.Modules)
    (hM : SheafOfModules.IsFiniteLocallyFree.{u, u, u} M) :
    SheafOfModules.IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback g).obj M) :=
  DCAG.Chow.isFiniteLocallyFree_pullback g M hM

section Single

variable {T X : Scheme.{u}} (g : T ⟶ X) {M N L : X.Modules}
  (hM : SheafOfModules.IsFiniteLocallyFree.{u, u, u} M)
  (hN : SheafOfModules.IsFiniteLocallyFree.{u, u, u} N)
  (hL : SheafOfModules.IsFiniteLocallyFree.{u, u, u} L)

/-- The pullback of the dual of a morphism. -/
theorem pullback_map_dualMap (ψ : M ⟶ N) : (Scheme.Modules.pullback g).map (dualMap ψ) =
    (pullbackDualSheafIso g N hN).hom ≫ dualMap ((Scheme.Modules.pullback g).map ψ) ≫
      (pullbackDualSheafIso g M hM).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact DCAG.AlgebraicGeometry.ProjectiveBundleCohomology.pullbackDualMap_naturality g ψ

include hM in
/-- The pullback of the morphism $L^\vee \to M$ given by a morphism $M^\vee \to L$. -/
theorem pullback_map_dualQuotient [IsIso (toDoubleDual M)]
    [IsIso (toDoubleDual ((Scheme.Modules.pullback g).obj M))] (x : dualSheaf M ⟶ L) :
    (Scheme.Modules.pullback g).map (dualQuotient x) = (pullbackDualSheafIso g L hL).hom ≫
      dualQuotient ((pullbackDualSheafIso g M hM).inv ≫ (Scheme.Modules.pullback g).map x) := by
  let c := pullbackDualSheafIso g M hM
  have : IsIso (dualMap c.hom) :=
    ⟨dualMap c.inv, by simp [← dualMap_comp], by simp [← dualMap_comp]⟩
  have h₁ : (Scheme.Modules.pullback g).map (toDoubleDual M) ≫
      (pullbackDualSheafIso g (dualSheaf M) (isFiniteLocallyFree_dualSheaf M hM)).hom =
        toDoubleDual ((Scheme.Modules.pullback g).obj M) ≫ dualMap c.hom :=
    DCAG.Chow.pullback_map_toDoubleDual g M
  have h₂ := dualQuotient_toDoubleDual ((pullbackDualSheafIso g M hM).inv ≫
    (Scheme.Modules.pullback g).map x)
  rw [← cancel_mono (toDoubleDual ((Scheme.Modules.pullback g).obj M)),
    ← cancel_mono (dualMap c.hom), Category.assoc, ← h₁, ← Functor.map_comp_assoc,
    dualQuotient_toDoubleDual, pullback_map_dualMap g (isFiniteLocallyFree_dualSheaf M hM) hL x,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc _ (dualQuotient _),
    h₂, dualMap_comp, Category.assoc, Category.assoc, ← dualMap_comp,
    c.hom_inv_id, dualMap_id, Category.comp_id]

include hN hL in
/-- The composition is zero if and only if the composition of the duals is. -/
theorem dualQuotient_comp_eq_zero_iff [IsIso (toDoubleDual M)] (x : dualSheaf M ⟶ L)
    (φ : M ⟶ N) : dualQuotient x ≫ φ = 0 ↔ dualMap φ ≫ x = 0 := by
  have := isIso_toDoubleDual_of_isFiniteLocallyFree N
  rw [← Preadditive.IsIso.comp_right_eq_zero _ (toDoubleDual N), dualQuotient_comp_toDoubleDual]
  exact ⟨eq_zero_of_dualMap_eq_zero hL _, fun h ↦ h ▸ dualMap_zero⟩

end Single

/-- A commutative square of isomorphisms, read on the inverses. -/
private theorem inv_comp_inv_comp_eq {C : Type*} [Category* C] {W W' X X' Y Y' : C} {a : W ≅ X}
    {b : X ≅ Y} {a' : W' ≅ X'} {b' : X' ≅ Y'} {s : W ⟶ W'} {d : Y ⟶ Y'}
    (e : s ≫ a'.hom ≫ b'.hom = a.hom ≫ b.hom ≫ d) :
    b.inv ≫ a.inv ≫ s = d ≫ b'.inv ≫ a'.inv := by
  rw [Iso.inv_comp_eq, Iso.inv_comp_eq, ← reassoc_of% e, b'.hom_inv_id_assoc, a'.hom_inv_id,
    Category.comp_id]

section Square

variable {P T A B X : Scheme.{u}} {q : A ⟶ X} {r : B ⟶ X} {F E : X.Modules}
  (hF : SheafOfModules.IsFiniteLocallyFree.{u, u, u} F)
  (hE : SheafOfModules.IsFiniteLocallyFree.{u, u, u} E) (θ : F ⟶ E)

/-- The dual of the identification of the two inverse images of a module on $X$. -/
theorem pullbackSquareIso_dualSheaf {p₁ : P ⟶ A} {p₂ : P ⟶ B} (h : p₁ ≫ q = p₂ ≫ r) :
    (pullbackSquareIso h.symm (dualSheaf F)).hom ≫
        (Scheme.Modules.pullback p₁).map (pullbackDualSheafIso q F hF).hom ≫
          (pullbackDualSheafIso p₁ _ (isFiniteLocallyFree_pullback_obj q F hF)).hom =
      (Scheme.Modules.pullback p₂).map (pullbackDualSheafIso r F hF).hom ≫
        (pullbackDualSheafIso p₂ _ (isFiniteLocallyFree_pullback_obj r F hF)).hom ≫
          dualMap (pullbackSquareIso h F).hom := by
  have hF₁: SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback q).obj F) :=
    isFiniteLocallyFree_pullback_obj q F hF
  have hF₂: SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback r).obj F) :=
    isFiniteLocallyFree_pullback_obj r F hF
  have k₁ : (Scheme.Modules.pullback p₁).map (pullbackDualSheafIso q F hF).hom ≫
      (pullbackDualSheafIso p₁ _ hF₁).hom =
        (Scheme.Modules.pullbackComp p₁ q).hom.app (dualSheaf F) ≫
          DCAG.Chow.pullbackDualMap (p₁ ≫ q) F ≫
            dualMap ((Scheme.Modules.pullbackComp p₁ q).hom.app F) :=
    (DCAG.Chow.pullbackDualMap_comp p₁ q F).symm
  have k₂ : (Scheme.Modules.pullback p₂).map (pullbackDualSheafIso r F hF).hom ≫
      (pullbackDualSheafIso p₂ _ hF₂).hom =
        (Scheme.Modules.pullbackComp p₂ r).hom.app (dualSheaf F) ≫
          DCAG.Chow.pullbackDualMap (p₂ ≫ r) F ≫
            dualMap ((Scheme.Modules.pullbackComp p₂ r).hom.app F) :=
    (DCAG.Chow.pullbackDualMap_comp p₂ r F).symm
  have k (g g' : P ⟶ X) (e : g = g') : (Scheme.Modules.pullbackCongr e.symm).hom.app (dualSheaf F) ≫
      DCAG.Chow.pullbackDualMap g F =
        DCAG.Chow.pullbackDualMap g' F ≫ dualMap ((Scheme.Modules.pullbackCongr e).hom.app F) := by
    subst e
    simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
    exact (Category.id_comp _).trans ((whisker_eq _ (dualMap_id _)).trans (Category.comp_id _)).symm
  rw [k₁, reassoc_of% k₂]
  simp only [pullbackSquareIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Category.assoc, dualMap_comp, Iso.inv_hom_id_app_assoc]
  have e : dualMap ((Scheme.Modules.pullbackComp p₂ r).hom.app F) ≫
      dualMap ((Scheme.Modules.pullbackComp p₂ r).inv.app F) = 𝟙 _ := by
    rw [← dualMap_comp, Iso.inv_hom_id_app]
    exact dualMap_id _
  refine whisker_eq _ ((Category.assoc _ _ _).symm.trans ((eq_whisker (k _ _ h) _).trans
    ((Category.assoc _ _ _).trans (Eq.symm ((Category.assoc _ _ _).trans (whisker_eq _ ?_))))))
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker e _).trans (Category.id_comp _))

/-- The section $s_1 \colon L_1^\vee \to q^*F \to q^*E$ given by $q^*F^\vee \to L_1$. -/
def leftSection [IsIso (toDoubleDual ((Scheme.Modules.pullback q).obj F))] {L₁ : A.Modules}
    (t₁ : (Scheme.Modules.pullback q).obj (dualSheaf F) ⟶ L₁) :
    dualSheaf L₁ ⟶ (Scheme.Modules.pullback q).obj E :=
  dualQuotient ((pullbackDualSheafIso q F hF).inv ≫ t₁) ≫ (Scheme.Modules.pullback q).map θ

/-- The section $s_2 \colon L_2^\vee \to r^*E^\vee \to r^*F^\vee$ given by $r^*E \to L_2$. -/
def rightSection {L₂ : B.Modules} (t₂ : (Scheme.Modules.pullback r).obj E ⟶ L₂) :
    dualSheaf L₂ ⟶ (Scheme.Modules.pullback r).obj (dualSheaf F) :=
  dualMap ((Scheme.Modules.pullback r).map θ ≫ t₂) ≫ (pullbackDualSheafIso r F hF).inv

include hE in
/-- The section $s_1$ and the morphism $q^*E^\vee \to L_1$ have the same zeros. -/
theorem pullback_map_leftSection_eq_zero_iff
    [IsIso (toDoubleDual ((Scheme.Modules.pullback q).obj F))] {L₁ : A.Modules}
    (hL₁ : SheafOfModules.IsFiniteLocallyFree.{u, u, u} L₁)
    (t₁ : (Scheme.Modules.pullback q).obj (dualSheaf F) ⟶ L₁) (f : T ⟶ A) :
    (Scheme.Modules.pullback f).map (leftSection hF θ t₁) = 0 ↔
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback q).map (dualMap θ) ≫ t₁) = 0 := by
  rw [leftSection, pullback_map_dualQuotient_comp_eq_zero_iff
    (isFiniteLocallyFree_pullback_obj q E hE) hL₁, pullback_map_dualMap q hF hE,
    Category.assoc, Category.assoc, Functor.map_comp _ (pullbackDualSheafIso q E hE).hom,
    Preadditive.IsIso.comp_left_eq_zero]

/-- The section $s_2$ and the morphism $r^*F \to L_2$ have the same zeros. -/
theorem pullback_map_rightSection_eq_zero_iff {L₂ : B.Modules}
    (hL₂ : SheafOfModules.IsFiniteLocallyFree.{u, u, u} L₂)
    (t₂ : (Scheme.Modules.pullback r).obj E ⟶ L₂) (f : T ⟶ B) :
    (Scheme.Modules.pullback f).map (rightSection hF θ t₂) = 0 ↔
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback r).map θ ≫ t₂) = 0 := by
  rw [rightSection, Functor.map_comp, Preadditive.IsIso.comp_right_eq_zero,
    pullback_map_dualMap_eq_zero_iff (isFiniteLocallyFree_pullback_obj r F hF) hL₂]

/-- The identification of the two inverse images is natural. -/
theorem map_pullbackSquareIso {p₁ : P ⟶ A} {p₂ : P ⟶ B} (h : p₁ ≫ q = p₂ ≫ r) :
    (Scheme.Modules.pullback p₁).map ((Scheme.Modules.pullback q).map θ) ≫
        (pullbackSquareIso h E).hom = (pullbackSquareIso h F).hom ≫
      (Scheme.Modules.pullback p₂).map ((Scheme.Modules.pullback r).map θ) := by
  have n₁ := (Scheme.Modules.pullbackComp p₁ q).hom.naturality θ
  have n₂ := (Scheme.Modules.pullbackCongr h).hom.naturality θ
  have n₃ := (Scheme.Modules.pullbackComp p₂ r).inv.naturality θ
  simp only [Functor.comp_map] at n₁ n₃
  simp only [pullbackSquareIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Category.assoc, reassoc_of% n₁, reassoc_of% n₂, n₃]

variable {L₁ : A.Modules} {L₂ : B.Modules}
  (hL₁ : SheafOfModules.IsFiniteLocallyFree.{u, u, u} L₁)
  (hL₂ : SheafOfModules.IsFiniteLocallyFree.{u, u, u} L₂)

/-- The morphism $(p_1^*q^*F)^\vee \to p_1^*L_1$ on $P$ given by $q^*F^\vee \to L_1$. -/
def pullbackDualQuotient (p₁ : P ⟶ A) (t₁ : (Scheme.Modules.pullback q).obj (dualSheaf F) ⟶ L₁) :
    dualSheaf ((Scheme.Modules.pullback p₁).obj ((Scheme.Modules.pullback q).obj F)) ⟶
      (Scheme.Modules.pullback p₁).obj L₁ :=
  (pullbackDualSheafIso p₁ _ (isFiniteLocallyFree_pullback_obj q F hF)).inv ≫
    (Scheme.Modules.pullback p₁).map ((pullbackDualSheafIso q F hF).inv ≫ t₁)

/-- An epimorphism gives an epimorphism. -/
instance (p₁ : P ⟶ A) (t₁ : (Scheme.Modules.pullback q).obj (dualSheaf F) ⟶ L₁) [Epi t₁] :
    Epi (pullbackDualQuotient hF p₁ t₁) := by
  unfold pullbackDualQuotient
  infer_instance

/-- The morphism $p_1^*q^*F \to p_2^*r^*E$ on $P$ given by $\theta$. -/
def pullbackMorphism {p₁ : P ⟶ A} {p₂ : P ⟶ B} (h : p₁ ≫ q = p₂ ≫ r) :
    (Scheme.Modules.pullback p₁).obj ((Scheme.Modules.pullback q).obj F) ⟶
      (Scheme.Modules.pullback p₂).obj ((Scheme.Modules.pullback r).obj E) :=
  (pullbackSquareIso h F).hom ≫ (Scheme.Modules.pullback p₂).map ((Scheme.Modules.pullback r).map θ)

/-- The morphism $(p_1^*L_1)^\vee \to p_2^*L_2$ on $P$ given by $L_1^\vee \to F \to E \to L_2$. -/
def incidencePairing {p₁ : P ⟶ A} {p₂ : P ⟶ B} [IsIso (toDoubleDual
    ((Scheme.Modules.pullback p₁).obj ((Scheme.Modules.pullback q).obj F)))] (h : p₁ ≫ q = p₂ ≫ r)
    (t₁ : (Scheme.Modules.pullback q).obj (dualSheaf F) ⟶ L₁)
    (t₂ : (Scheme.Modules.pullback r).obj E ⟶ L₂) :
    dualSheaf ((Scheme.Modules.pullback p₁).obj L₁) ⟶ (Scheme.Modules.pullback p₂).obj L₂ :=
  dualQuotient (pullbackDualQuotient hF p₁ t₁) ≫ pullbackMorphism θ h ≫
    (Scheme.Modules.pullback p₂).map t₂

/-- The pairing as a composition on $P$. -/
theorem incidencePairing_eq {p₁ : P ⟶ A} {p₂ : P ⟶ B} [IsIso (toDoubleDual
    ((Scheme.Modules.pullback p₁).obj ((Scheme.Modules.pullback q).obj F)))] (h : p₁ ≫ q = p₂ ≫ r)
    (t₁ : (Scheme.Modules.pullback q).obj (dualSheaf F) ⟶ L₁)
    (t₂ : (Scheme.Modules.pullback r).obj E ⟶ L₂) :
    incidencePairing hF θ h t₁ t₂ = dualQuotient (pullbackDualQuotient hF p₁ t₁) ≫
      pullbackMorphism θ h ≫ (Scheme.Modules.pullback p₂).map t₂ := by
  rw [incidencePairing]

/-- The composition with a morphism from the second factor. -/
theorem pullbackMorphism_comp_map {p₁ : P ⟶ A} {p₂ : P ⟶ B} (h : p₁ ≫ q = p₂ ≫ r)
    (t₂ : (Scheme.Modules.pullback r).obj E ⟶ L₂) :
    pullbackMorphism θ h ≫ (Scheme.Modules.pullback p₂).map t₂ = (pullbackSquareIso h F).hom ≫
      (Scheme.Modules.pullback p₂).map ((Scheme.Modules.pullback r).map θ ≫ t₂) := by
  rw [pullbackMorphism, Category.assoc, ← Functor.map_comp]

/-- The composition of the dual with a morphism from the first factor. -/
theorem dualMap_pullbackMorphism_comp {p₁ : P ⟶ A} {p₂ : P ⟶ B} (h : p₁ ≫ q = p₂ ≫ r)
    (t₁ : (Scheme.Modules.pullback q).obj (dualSheaf F) ⟶ L₁) :
    dualMap (pullbackMorphism θ h) ≫ pullbackDualQuotient hF p₁ t₁ =
      (dualMap (pullbackSquareIso h E).hom ≫
        (pullbackDualSheafIso p₁ _ (isFiniteLocallyFree_pullback_obj q E hE)).inv ≫
          (Scheme.Modules.pullback p₁).map (pullbackDualSheafIso q E hE).inv) ≫
        (Scheme.Modules.pullback p₁).map ((Scheme.Modules.pullback q).map (dualMap θ) ≫ t₁) := by
  have k₁ := pullback_map_dualMap p₁ (isFiniteLocallyFree_pullback_obj q F hF)
    (isFiniteLocallyFree_pullback_obj q E hE) ((Scheme.Modules.pullback q).map θ)
  have k₂ := pullback_map_dualMap q hF hE θ
  have k₃ : (pullbackDualSheafIso q E hE).inv ≫ (Scheme.Modules.pullback q).map (dualMap θ) ≫ t₁ =
      dualMap ((Scheme.Modules.pullback q).map θ) ≫ (pullbackDualSheafIso q F hF).inv ≫ t₁ := by
    rw [k₂, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]
  rw [pullbackMorphism, ← map_pullbackSquareIso, dualMap_comp, pullbackDualQuotient,
    Category.assoc, Category.assoc, Category.assoc,
    ← Functor.map_comp _ (pullbackDualSheafIso q E hE).inv,
    k₃, Functor.map_comp _ (dualMap _), k₁, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]

/-- The pairing of $s_1$ with $t_2$, as a composition on $P$. -/
theorem pullbackPairing_leftSection [IsIso (toDoubleDual ((Scheme.Modules.pullback q).obj F))]
    {p₁ : P ⟶ A} {p₂ : P ⟶ B} [IsIso (toDoubleDual
      ((Scheme.Modules.pullback p₁).obj ((Scheme.Modules.pullback q).obj F)))]
    (h : p₁ ≫ q = p₂ ≫ r) (t₁ : (Scheme.Modules.pullback q).obj (dualSheaf F) ⟶ L₁)
    (t₂ : (Scheme.Modules.pullback r).obj E ⟶ L₂) :
    pullbackPairing h (leftSection hF θ t₁) t₂ = (pullbackDualSheafIso p₁ L₁ hL₁).hom ≫
      dualQuotient (pullbackDualQuotient hF p₁ t₁) ≫ pullbackMorphism θ h ≫
        (Scheme.Modules.pullback p₂).map t₂ := by
  rw [pullbackPairing, leftSection, Functor.map_comp,
    pullback_map_dualQuotient p₁ (isFiniteLocallyFree_pullback_obj q F hF) hL₁, Category.assoc,
    Category.assoc, reassoc_of% (map_pullbackSquareIso θ h), pullbackMorphism, Category.assoc]
  rfl

/-- The pairing of $s_2$ with $t_1$, as a composition on $P$. -/
theorem pullbackPairing_rightSection {p₁ : P ⟶ A} {p₂ : P ⟶ B} (h : p₁ ≫ q = p₂ ≫ r)
    (t₁ : (Scheme.Modules.pullback q).obj (dualSheaf F) ⟶ L₁)
    (t₂ : (Scheme.Modules.pullback r).obj E ⟶ L₂) :
    pullbackPairing h.symm (rightSection hF θ t₂) t₁ = (pullbackDualSheafIso p₂ L₂ hL₂).hom ≫
      dualMap (pullbackMorphism θ h ≫ (Scheme.Modules.pullback p₂).map t₂) ≫
        pullbackDualQuotient hF p₁ t₁ := by
  have hF₁ := isFiniteLocallyFree_pullback_obj q F hF
  have hF₂ := isFiniteLocallyFree_pullback_obj r F hF
  have e := inv_comp_inv_comp_eq
    (a := (Scheme.Modules.pullback p₂).mapIso (pullbackDualSheafIso r F hF))
    (b := pullbackDualSheafIso p₂ _ hF₂)
    (a' := (Scheme.Modules.pullback p₁).mapIso (pullbackDualSheafIso q F hF))
    (b' := pullbackDualSheafIso p₁ _ hF₁) (pullbackSquareIso_dualSheaf hF h)
  simp only [Functor.mapIso_inv] at e
  rw [pullbackPairing, rightSection, Functor.map_comp, pullback_map_dualMap p₂ hF₂ hL₂,
    pullbackMorphism_comp_map, dualMap_comp, pullbackDualQuotient,
    Functor.map_comp _ (pullbackDualSheafIso q F hF).inv]
  simp only [Category.assoc]
  exact whisker_eq _ (whisker_eq _ (by simpa only [Category.assoc] using eq_whisker e _))

include hF hL₁ hL₂ in
/-- **The two pairings have the same zeros.** -/
theorem pullbackPairing_leftSection_eq_zero_iff
    [IsIso (toDoubleDual ((Scheme.Modules.pullback q).obj F))] {p₁ : P ⟶ A} {p₂ : P ⟶ B}
    (h : p₁ ≫ q = p₂ ≫ r) (t₁ : (Scheme.Modules.pullback q).obj (dualSheaf F) ⟶ L₁)
    (t₂ : (Scheme.Modules.pullback r).obj E ⟶ L₂) :
    pullbackPairing h (leftSection hF θ t₁) t₂ = 0 ↔
      pullbackPairing h.symm (rightSection hF θ t₂) t₁ = 0 := by
  have : SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback p₁).obj ((Scheme.Modules.pullback q).obj F)) :=
    isFiniteLocallyFree_pullback_obj p₁ _ (isFiniteLocallyFree_pullback_obj q F hF)
  have := isIso_toDoubleDual_of_isFiniteLocallyFree
    ((Scheme.Modules.pullback p₁).obj ((Scheme.Modules.pullback q).obj F))
  rw [pullbackPairing_leftSection hF θ hL₁, pullbackPairing_rightSection hF θ hL₂,
    Preadditive.IsIso.comp_left_eq_zero (pullbackDualSheafIso p₁ L₁ hL₁).hom,
    Preadditive.IsIso.comp_left_eq_zero (pullbackDualSheafIso p₂ L₂ hL₂).hom]
  exact dualQuotient_comp_eq_zero_iff (isFiniteLocallyFree_pullback_obj p₂ _ hL₂)
    (isFiniteLocallyFree_pullback_obj p₁ _ hL₁) _ _

end Square

end AlgebraicGeometry.Scheme.Modules
