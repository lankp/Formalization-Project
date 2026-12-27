/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CategoricalPreliminaries.Defs
public import FourierMukai.ForMathlib.CategoryTheory.Adjunction.Mates

/-!
# The structure isomorphisms of a section

Let `P` be a pullback–pushforward datum (`PullPushData`) and `Δ : Y ⟶ W` a section of `r : W ⟶ Y`.
The structure isomorphisms of `P` give `Lr^* ⋙ LΔ^* ≅ 𝟭` and `RΔ_* ⋙ Rr_* ≅ 𝟭`.

## Main definitions

* `sectionCompIso`: for functors with `t ≅ 𝟭`, `RΔ ⋙ R₂ ≅ 𝟭` and `L₁ ⋙ LΔ ≅ 𝟭`, the isomorphism
  `L₁ ⋙ (LΔ ⋙ t ⋙ RΔ) ⋙ R₂ ≅ 𝟭`.
* `PullPushData.sectionPullIso`: `Lr^* ⋙ LΔ^* ≅ 𝟭`.
* `PullPushData.sectionPushIso`: `RΔ_* ⋙ Rr_* ≅ 𝟭`.

## Main results

* `PullPushData.conjugateEquiv_sectionPullIso_hom`: these two isomorphisms are conjugate.
* `unit_comp_hom_app_comp_hom_app`: for an adjunction `L ⊣ R` with conjugate isomorphisms `L ≅ 𝟭`
  and `R ≅ 𝟭`, the unit followed by them is the identity.

## References

* [GL26, Section 7.2]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe v u v₁ u₁

namespace FourierMukai.CategoricalPreliminaries

/-- For functors with `t ≅ 𝟭`, `RΔ ⋙ R₂ ≅ 𝟭` and `L₁ ⋙ LΔ ≅ 𝟭`, the isomorphism
`L₁ ⋙ (LΔ ⋙ t ⋙ RΔ) ⋙ R₂ ≅ 𝟭`. -/
def sectionCompIso {D₀ W₀ : Type*} [Category* D₀] [Category* W₀] {L₁ : D₀ ⥤ W₀} {LΔ : W₀ ⥤ D₀}
    {t : D₀ ⥤ D₀} {RΔ : D₀ ⥤ W₀} {R₂ : W₀ ⥤ D₀} (lam : t ≅ 𝟭 D₀) (i : RΔ ⋙ R₂ ≅ 𝟭 D₀)
    (j : L₁ ⋙ LΔ ≅ 𝟭 D₀) : L₁ ⋙ (LΔ ⋙ t ⋙ RΔ) ⋙ R₂ ≅ 𝟭 D₀ :=
  NatIso.ofComponents
    (fun F ↦ R₂.mapIso (RΔ.mapIso (lam.app (LΔ.obj (L₁.obj F)))) ≪≫
      i.app (LΔ.obj (L₁.obj F)) ≪≫ j.app F)
    (fun {F F'} φ ↦ by
      have h₁ := lam.hom.naturality (LΔ.map (L₁.map φ))
      have h₂ := i.hom.naturality (LΔ.map (L₁.map φ))
      have h₃ := j.hom.naturality φ
      simp only [Functor.comp_map, Functor.id_map] at h₁ h₂ h₃
      simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
        Functor.id_map, Category.assoc]
      rw [← R₂.map_comp_assoc, ← RΔ.map_comp, h₁, RΔ.map_comp, R₂.map_comp_assoc,
        reassoc_of% h₂, h₃])

/-- The components of `sectionCompIso`. -/
theorem sectionCompIso_hom_app {D₀ W₀ : Type*} [Category* D₀] [Category* W₀] {L₁ : D₀ ⥤ W₀}
    {LΔ : W₀ ⥤ D₀} {t : D₀ ⥤ D₀} {RΔ : D₀ ⥤ W₀} {R₂ : W₀ ⥤ D₀} (lam : t ≅ 𝟭 D₀)
    (i : RΔ ⋙ R₂ ≅ 𝟭 D₀) (j : L₁ ⋙ LΔ ≅ 𝟭 D₀) (F : D₀) :
    (sectionCompIso lam i j).hom.app F =
      R₂.map (RΔ.map (lam.hom.app (LΔ.obj (L₁.obj F)))) ≫ i.hom.app (LΔ.obj (L₁.obj F)) ≫
        j.hom.app F :=
  rfl

/-- Let `L ⊣ R` with isomorphisms `j : L ≅ 𝟭` and `i : R ≅ 𝟭` that are conjugate.  Then the unit
followed by `i` and `j` is the identity. -/
theorem unit_comp_hom_app_comp_hom_app {D : Type*} [Category* D] {L R : D ⥤ D} (adj : L ⊣ R)
    (j : L ≅ 𝟭 D) (i : R ≅ 𝟭 D) (h : conjugateEquiv Adjunction.id adj j.hom = i.inv) (X : D) :
    adj.unit.app X ≫ i.hom.app (L.obj X) ≫ j.hom.app X = 𝟙 X := by
  have h₁ := unit_conjugateEquiv Adjunction.id adj j.hom X
  rw [h] at h₁
  have h₂ := i.hom.naturality (j.hom.app X)
  simp only [Functor.id_map] at h₂
  refine (congrArg (adj.unit.app X ≫ ·) h₂.symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ i.hom.app X) h₁.symm).trans ?_)
  simp

end FourierMukai.CategoricalPreliminaries

namespace FourierMukai.CategoricalPreliminaries.PullPushData

variable {S : Type u} [Category.{v} S] (P : PullPushData.{v, u, v₁, u₁} S)
  {Y W : S} (Δ : Y ⟶ W)

/-- `Lr^* ⋙ LΔ^* ≅ 𝟭` for a section `Δ` of `r`. -/
def sectionPullIso (r : W ⟶ Y) (h : Δ ≫ r = 𝟙 Y) : P.pull r ⋙ P.pull Δ ≅ 𝟭 (P.obj Y) :=
  (P.pullComp Δ r).symm ≪≫ eqToIso (by rw [h]) ≪≫ P.pullId Y

/-- `Lr^* ⋙ LΔ^* ≅ 𝟭` as a composite of the isomorphisms of the pullback data. -/
theorem sectionPullIso_eq (r : W ⟶ Y) (h : Δ ≫ r = 𝟙 Y) :
    P.sectionPullIso Δ r h = (P.pullComp Δ r).symm ≪≫ eqToIso (by rw [h]) ≪≫ P.pullId Y :=
  rfl

/-- `RΔ_* ⋙ Rr_* ≅ 𝟭` for a section `Δ` of `r`. -/
def sectionPushIso (r : W ⟶ Y) (h : Δ ≫ r = 𝟙 Y) : P.push Δ ⋙ P.push r ≅ 𝟭 (P.obj Y) :=
  (P.pushComp Δ r).symm ≪≫ eqToIso (by rw [h]) ≪≫ P.pushId Y

/-- `RΔ_* ⋙ Rr_* ≅ 𝟭` as a composite of the isomorphisms of the pullback data. -/
theorem sectionPushIso_eq (r : W ⟶ Y) (h : Δ ≫ r = 𝟙 Y) :
    P.sectionPushIso Δ r h = (P.pushComp Δ r).symm ≪≫ eqToIso (by rw [h]) ≪≫ P.pushId Y :=
  rfl

/-- `Lr^* ⋙ LΔ^* ≅ 𝟭` and `RΔ_* ⋙ Rr_* ≅ 𝟭` are conjugate. -/
theorem conjugateEquiv_sectionPullIso_hom (r : W ⟶ Y) (h : Δ ≫ r = 𝟙 Y) :
    conjugateEquiv Adjunction.id ((P.adj r).comp (P.adj Δ)) (P.sectionPullIso Δ r h).hom =
      (P.sectionPushIso Δ r h).inv := by
  have key : ∀ (k : Y ⟶ Y) (hk : k = 𝟙 Y),
      conjugateEquiv Adjunction.id (P.adj k)
          (eqToHom (congrArg (fun m ↦ P.pull m) hk) ≫ (P.pullId Y).hom) =
        (P.pushId Y).inv ≫ eqToHom (congrArg (fun m ↦ P.push m) hk.symm) := by
    rintro _ rfl
    simpa using P.conj_id Y
  have hc := Adjunction.conjugateEquiv_inv_eq_hom _ _ (P.conj_comp Δ r)
  have h₂ := conjugateEquiv_comp Adjunction.id (P.adj (Δ ≫ r)) ((P.adj r).comp (P.adj Δ))
    (eqToHom (congrArg (fun m ↦ P.pull m) h) ≫ (P.pullId Y).hom) (P.pullComp Δ r).inv
  rw [hc, key _ h] at h₂
  simpa [sectionPullIso, sectionPushIso] using h₂.symm

end FourierMukai.CategoricalPreliminaries.PullPushData
