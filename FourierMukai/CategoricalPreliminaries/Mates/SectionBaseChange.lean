/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CategoricalPreliminaries.Mates.BaseChange
public import FourierMukai.CategoricalPreliminaries.Mates.Section

/-!
# The base change morphism of a square with a section

Let `P` be a pullback–pushforward datum (`PullPushData`), `p, q : W ⟶ Y` and `π : Y ⟶ Z` with
`p ≫ π = q ≫ π`, and `Δ : Y ⟶ W` a common section of `p` and `q`.  The diagram

```
Y --Δ--> W --p--> Y
|1       |q       |π
Y --1--> Y --π--> Z
```

consists of two commutative squares, and its outer rectangle is the square with sides `1`, `1`, `π`,
`π`.  The base change morphism of the left square is `Rq_*` of the unit of `LΔ^* ⊣ RΔ_*`, that of
the outer rectangle is the counit of `Lπ^* ⊣ Rπ_*`, and the base change morphisms compose along the
pasting.  Hence the counit of `Lπ^* ⊣ Rπ_*` is the base change morphism of the right square followed
by the unit of `LΔ^* ⊣ RΔ_*`.

## Main results

* `PullPushData.theta_section_app`: the base change morphism of the left square.
* `PullPushData.theta_id_app`: the base change morphism of the outer rectangle.
* `PullPushData.theta_app_comp_map_unit_app`: the counit as a composite.

## References

* [GL26, Lemma 7.2, Remark 7.5, Lemma-Definition 7.13 and Lemma 7.17]
* [Lan26g, Lemma 7.4]
-/

public section

open CategoryTheory CategoryTheory.Functor

universe v u v₁ u₁

/-- The components of the natural transformation given by a unit `𝟭 ⟶ LΔ ⋙ RΔ` and isomorphisms
`RΔ ⋙ R₂ ≅ 𝟭` and `L₁ ⋙ LΔ ≅ 𝟭`. -/
theorem FourierMukai.CategoricalPreliminaries.whiskerLeft_unit_comp_app {D₀ W₀ : Type*}
    [Category* D₀] [Category* W₀]
    {L₁ : D₀ ⥤ W₀} {LΔ : W₀ ⥤ D₀} {RΔ : D₀ ⥤ W₀} {R₂ : W₀ ⥤ D₀} (a : 𝟭 W₀ ⟶ LΔ ⋙ RΔ)
    (i : RΔ ⋙ R₂ ⟶ 𝟭 D₀) (j : L₁ ⋙ LΔ ⟶ 𝟭 D₀) (F : D₀) :
    (whiskerLeft L₁ (whiskerRight a R₂) ≫ whiskerLeft (L₁ ⋙ LΔ) i ≫ j).app F =
      R₂.map (a.app (L₁.obj F)) ≫ i.app (LΔ.obj (L₁.obj F)) ≫ j.app F :=
  rfl

namespace FourierMukai.CategoricalPreliminaries.PullPushData

variable {S : Type u} [Category.{v} S] (P : PullPushData.{v, u, v₁, u₁} S) {Y W Z : S}

/-- The counit of `L1^* ⊣ R1_*` is given by the isomorphisms `L1^* ≅ 1` and `R1_* ≅ 1`. -/
theorem adj_id_counit_app (x : P.obj Y) :
    (P.adj (𝟙 Y)).counit.app x =
      (P.pullId Y).hom.app ((P.push (𝟙 Y)).obj x) ≫ (P.pushId Y).hom.app x := by
  have h := conjugateEquiv_counit Adjunction.id (P.adj (𝟙 Y)) (P.pullId Y).hom x
  rw [P.conj_id] at h
  have h' : (P.pull (𝟙 Y)).map ((P.pushId Y).inv.app x) ≫ (P.adj (𝟙 Y)).counit.app x =
      (P.pullId Y).hom.app x := by
    simpa using h
  rw [← cancel_epi ((P.pull (𝟙 Y)).map ((P.pushId Y).inv.app x)), h']
  have h₂ := (P.pullId Y).hom.naturality ((P.pushId Y).inv.app x)
  simp only [Functor.id_map] at h₂
  rw [reassoc_of% h₂, Iso.inv_hom_id_app]
  exact (Category.comp_id _).symm

/-- **The base change morphism of the square of a section.**  For a section `Δ` of `q`, the base
change morphism `Rq_* ⟶ LΔ^*` of the square `1 ≫ 1 = Δ ≫ q` is `Rq_*` of the unit of `LΔ^* ⊣ RΔ_*`,
followed by `Rq_*RΔ_* ≅ 1`: it is the left mate of the pseudofunctoriality isomorphism of `R(-)_*`,
and the adjunction along the bottom side is the identity adjunction. -/
theorem theta_section_app {Δ : Y ⟶ W} {q : W ⟶ Y} (h : Δ ≫ q = 𝟙 Y)
    (sl : CommSq (𝟙 Y) Δ (𝟙 Y) q) (x : P.obj W) :
    (P.theta sl).app x ≫ (P.pushId Y).hom.app ((P.pull Δ).obj x) =
      (P.pullId Y).hom.app ((P.push q).obj x) ≫ (P.push q).map ((P.adj Δ).unit.app x) ≫
        (P.sectionPushIso Δ q h).hom.app ((P.pull Δ).obj x) := by
  have hρ (z : P.obj Y) : (P.rho sl).hom.app z ≫ (P.pushId Y).hom.app ((P.push (𝟙 Y)).obj z) ≫
      (P.pushId Y).hom.app z = (P.sectionPushIso Δ q h).hom.app z := by
    have h₁ := congr_app (P.push_comp_id (𝟙 Y)) z
    simp only [NatTrans.comp_app, whiskerLeft_app, eqToHom_app, rightUnitor_inv_app] at h₁
    simp only [rho_hom, NatTrans.comp_app, eqToHom_app, Category.assoc, sectionPushIso,
      Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
    rw [reassoc_of% h₁]
    simp
  have hN := (P.pullId Y).hom.naturality
    ((P.push q).map ((P.adj Δ).unit.app x) ≫ (P.rho sl).hom.app ((P.pull Δ).obj x))
  rw [P.theta_eq_mateEquiv_symm sl, ← hρ]
  simp only [mateEquiv_symm_apply, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    associator_hom_app, associator_inv_app, leftUnitor_inv_app, rightUnitor_hom_app,
    Functor.id_map, Functor.map_comp, CategoryTheory.Functor.map_id, Category.assoc,
    Category.id_comp, Category.comp_id, adj_id_counit_app, Functor.comp_obj, Functor.comp_map,
    Functor.id_obj] at hN ⊢
  rw [reassoc_of% hN]

/-- **The base change morphism of the square `1 ≫ π = 1 ≫ π` is the counit** of `Lπ^* ⊣ Rπ_*`, for
sides `k = 1` and `m = π`: it is the left mate of the identity of `Rπ_*`, and the adjunction along
the top side is the identity adjunction. -/
theorem theta_id_app {π m : Y ⟶ Z} {k : Y ⟶ Y} (hk : k = 𝟙 Y) (hm : m = π)
    (sq : CommSq (𝟙 Y) k m π) (x : P.obj Y) :
    (P.theta sq).app x ≫ (P.pushId Y).hom.app ((P.pull k).obj x) ≫
        eqToHom (congrArg (fun a ↦ (P.pull a).obj x) hk) ≫ (P.pullId Y).hom.app x =
      eqToHom (congrArg (fun a ↦ (P.pull a).obj ((P.push π).obj x)) hm) ≫
        (P.adj π).counit.app x := by
  subst hk hm
  have hρ : (P.rho sq).hom = 𝟙 _ := by simp [rho_hom]
  have hu := unit_comp_hom_app_comp_hom_app (P.adj (𝟙 Y)) (P.pullId Y) (P.pushId Y)
    (P.conj_id Y) x
  have hc := (P.adj m).counit.naturality ((P.adj (𝟙 Y)).unit.app x)
  rw [P.theta_eq_mateEquiv_symm sq, hρ]
  simp only [mateEquiv_symm_apply, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    associator_hom_app, associator_inv_app, leftUnitor_inv_app, rightUnitor_hom_app,
    NatTrans.id_app, CategoryTheory.Functor.map_id, Category.assoc, Category.id_comp,
    Category.comp_id, eqToHom_refl, Functor.comp_obj, Functor.comp_map, Functor.id_obj,
    Functor.id_map] at hc ⊢
  rw [reassoc_of% hc, hu, Category.comp_id]

/-- **The counit through a square with a section.**  Let `p ≫ π = q ≫ π`, and let `Δ` be a section
of `p` and `q`.  Then the base change morphism `Lπ^*Rπ_* ⟶ Rq_*Lp^*`, followed by `Rq_*` of the
unit of `LΔ^* ⊣ RΔ_*` and the isomorphisms `Rq_*RΔ_* ≅ 1` and `LΔ^*Lp^* ≅ 1`, is the counit of
`Lπ^* ⊣ Rπ_*`: base change morphisms compose along the pasting of the two squares
([GL26, Lemma 7.17 (1)]). -/
theorem theta_app_comp_map_unit_app {Δ : Y ⟶ W} {p q : W ⟶ Y} {π : Y ⟶ Z} (hp : Δ ≫ p = 𝟙 Y)
    (hq : Δ ≫ q = 𝟙 Y) (sr : CommSq q p π π) (x : P.obj Y) :
    (P.theta sr).app x ≫ (P.push q).map ((P.adj Δ).unit.app ((P.pull p).obj x)) ≫
        (P.sectionPushIso Δ q hq).hom.app ((P.pull Δ).obj ((P.pull p).obj x)) ≫
          (P.sectionPullIso Δ p hp).hom.app x = (P.adj π).counit.app x := by
  have sl : CommSq (𝟙 Y) Δ (𝟙 Y) q := ⟨by rw [hq, Category.comp_id]⟩
  -- the outer rectangle, and the pasting
  have ho := P.theta_id_app hp (Category.id_comp π) (sl.vert_comp sr) x
  have hl := P.theta_section_app hq sl ((P.pull p).obj x)
  have hpaste := congr_app (P.theta_vert_comp sl sr) x
  have hn := (P.pushId Y).hom.naturality ((P.pullComp Δ p).inv.app x)
  have hn' := (P.pullId Y).hom.naturality ((P.theta sr).app x)
  have hi := congr_app (P.pull_id_comp π) ((P.push π).obj x)
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
    associator_inv_app, rightUnitor_inv_app, eqToHom_app, Category.id_comp, Category.comp_id,
    Functor.comp_obj, Functor.id_obj, Functor.id_map] at hpaste hn hn' hi
  rw [hpaste] at ho
  simp only [Category.assoc] at ho
  rw [reassoc_of% hn, reassoc_of% hl, reassoc_of% hn', reassoc_of% hi] at ho
  rw [← cancel_epi (eqToHom (congrArg (fun a ↦ (P.pull a).obj ((P.push π).obj x))
    (Category.id_comp π))), ← ho]
  simp [sectionPullIso, eqToHom_app]

/-- `theta_app_comp_map_unit_app` as an equality of natural transformations. -/
theorem theta_comp_whiskerLeft_unit {Δ : Y ⟶ W} {p q : W ⟶ Y} {π : Y ⟶ Z} (hp : Δ ≫ p = 𝟙 Y)
    (hq : Δ ≫ q = 𝟙 Y) (sr : CommSq q p π π) :
    P.theta sr ≫ whiskerLeft (P.pull p) (whiskerRight (P.adj Δ).unit (P.push q)) ≫
        whiskerLeft (P.pull p ⋙ P.pull Δ) (P.sectionPushIso Δ q hq).hom ≫
          (P.sectionPullIso Δ p hp).hom = (P.adj π).counit := by
  ext x
  exact P.theta_app_comp_map_unit_app hp hq sr x

end FourierMukai.CategoricalPreliminaries.PullPushData
