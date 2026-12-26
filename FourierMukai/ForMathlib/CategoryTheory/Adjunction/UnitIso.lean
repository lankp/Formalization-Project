/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Recognizing the unit of an adjunction as an isomorphism

Let `L ⊣ R`.  A morphism `x : X ⟶ R Y` that is an isomorphism and whose transpose `L X ⟶ Y` is an
isomorphism differs from the transpose of any other isomorphism `L X ≅ Y` by an automorphism of
`R Y`.

## Main results

* `CategoryTheory.Adjunction.isIso_unit_app_comp_map_of_isIso`: the transpose of an isomorphism
  `L X ≅ Y` is an isomorphism as soon as some isomorphism `X ⟶ R Y` has an invertible transpose.
* `CategoryTheory.Adjunction.isIso_map_unit_iff_of_mates`,
  `CategoryTheory.Adjunction.isIso_map_counit_iff_of_mates`: units and counits through a mate.
* `CategoryTheory.Adjunction.isIso_map_unit_counit_iff_of_mates_ofNatIso`: the same for adjunctions
  transported along isomorphisms of their functors.
-/

namespace CategoryTheory

/-- A morphism equal to an isomorphism is an isomorphism. -/
theorem IsIso.of_eq {C : Type*} [Category* C] {X Y : C} {f g : X ⟶ Y} (h : f = g)
    (hg : IsIso g) : IsIso f :=
  h ▸ hg

/-- **The transpose of an isomorphism.**  Let `L ⊣ R` be an adjunction and `x : X ⟶ R Y` an
isomorphism whose transpose `L X ⟶ Y` is an isomorphism.  Then the transpose
`X ⟶ R L X ⟶ R Y` of every isomorphism `e : L X ≅ Y` is an isomorphism. -/
theorem Adjunction.isIso_unit_app_comp_map_of_isIso {C D : Type*} [Category* C]
    [Category* D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {X : C} {Y : D} (x : X ⟶ R.obj Y)
    (hx : IsIso x) (hx' : IsIso (L.map x ≫ adj.counit.app Y)) (e : L.obj X ≅ Y) :
    IsIso (adj.unit.app X ≫ R.map e.hom) := by
  have h1 : x = adj.unit.app X ≫ R.map (L.map x ≫ adj.counit.app Y) := by simp
  have h : adj.unit.app X ≫ R.map e.hom =
      x ≫ R.map (inv (L.map x ≫ adj.counit.app Y) ≫ e.hom) := by
    refine Eq.trans ?_ (congrArg (· ≫ R.map (inv (L.map x ≫ adj.counit.app Y) ≫ e.hom)) h1).symm
    rw [Category.assoc, ← R.map_comp, IsIso.hom_inv_id_assoc]
  rw [h]
  infer_instance

namespace Adjunction

/-! ### Units and counits through a mate -/

section Mates

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C₁ : Type u₁} [Category.{v₁} C₁] {D₁ : Type u₂} [Category.{v₂} D₁]
  {C₂ : Type u₃} [Category.{v₃} C₂] {D₂ : Type u₄} [Category.{v₄} D₂]
  {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁} {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂} {G : C₁ ⥤ C₂} {H : D₁ ⥤ D₂}

/-- If `α : R₁ ⋙ G ⟶ H ⋙ R₂` and its left mate `G ⋙ L₂ ⟶ L₁ ⋙ H` are isomorphisms, then `G`
carries the unit of `L₁ ⊣ R₁` at `c` to an isomorphism iff the unit of `L₂ ⊣ R₂` at `G c` is one
(`unit_mateEquiv_symm`). -/
theorem isIso_map_unit_iff_of_mates (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare R₁ H G R₂)
    (hα : IsIso α) (hlam : IsIso ((mateEquiv adj₁ adj₂).symm α)) (c : C₁) :
    IsIso (G.map (adj₁.unit.app c)) ↔ IsIso (adj₂.unit.app (G.obj c)) := by
  have h := unit_mateEquiv_symm adj₁ adj₂ α c
  constructor
  · intro hu
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance
      ((congrArg IsIso h).mp (@IsIso.comp_isIso _ _ _ _ _ _ _ hu inferInstance))
  · intro hu
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance
      ((congrArg IsIso h).mpr (@IsIso.comp_isIso _ _ _ _ _ _ _ hu inferInstance))

/-- The same for the counits: `H` carries the counit of `L₁ ⊣ R₁` at `d` to an isomorphism iff
the counit of `L₂ ⊣ R₂` at `H d` is one (`mateEquiv_counit_symm`). -/
theorem isIso_map_counit_iff_of_mates (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare R₁ H G R₂)
    (hα : IsIso α) (hlam : IsIso ((mateEquiv adj₁ adj₂).symm α)) (d : D₁) :
    IsIso (H.map (adj₁.counit.app d)) ↔ IsIso (adj₂.counit.app (H.obj d)) := by
  have h := mateEquiv_counit_symm adj₁ adj₂ α d
  constructor
  · intro hu
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance
      ((congrArg IsIso h).mpr (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hu))
  · intro hu
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance
      ((congrArg IsIso h).mp (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hu))

end Mates

section Transport

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]
  {F F' : C ⥤ D} {R R' : D ⥤ C}

/-- Transporting an adjunction along isomorphisms of its functors does not change whether (the image
under `G` of) a component of its unit is invertible. -/
theorem isIso_map_unit_ofNatIso_iff (adj : F ⊣ R) (e₁ : F ≅ F') (e₂ : R ≅ R') (G : C ⥤ E)
    (c : C) :
    IsIso (G.map (((adj.ofNatIsoLeft e₁).ofNatIsoRight e₂).unit.app c)) ↔
      IsIso (G.map (adj.unit.app c)) := by
  simp only [Adjunction.ofNatIsoRight, Adjunction.ofNatIsoLeft, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, G.map_comp]
  constructor
  · intro h
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance
      (@IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance h)
  · intro _; infer_instance

/-- `isIso_map_unit_ofNatIso_iff` for `G = 𝟭`. -/
theorem isIso_unit_ofNatIso_iff (adj : F ⊣ R) (e₁ : F ≅ F') (e₂ : R ≅ R') (c : C) :
    IsIso (((adj.ofNatIsoLeft e₁).ofNatIsoRight e₂).unit.app c) ↔ IsIso (adj.unit.app c) := by
  exact isIso_map_unit_ofNatIso_iff adj e₁ e₂ (𝟭 C) c

/-- `isIso_map_unit_ofNatIso_iff` for the counit. -/
theorem isIso_map_counit_ofNatIso_iff (adj : F ⊣ R) (e₁ : F ≅ F') (e₂ : R ≅ R') (G : D ⥤ E)
    (d : D) :
    IsIso (G.map (((adj.ofNatIsoLeft e₁).ofNatIsoRight e₂).counit.app d)) ↔
      IsIso (G.map (adj.counit.app d)) := by
  simp only [Adjunction.ofNatIsoRight, Adjunction.ofNatIsoLeft, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, G.map_comp]
  constructor
  · intro h
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance
      (@IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance h)
  · intro _; infer_instance

/-- `isIso_map_counit_ofNatIso_iff` for `G = 𝟭`. -/
theorem isIso_counit_ofNatIso_iff (adj : F ⊣ R) (e₁ : F ≅ F') (e₂ : R ≅ R') (d : D) :
    IsIso (((adj.ofNatIsoLeft e₁).ofNatIsoRight e₂).counit.app d) ↔ IsIso (adj.counit.app d) := by
  exact isIso_map_counit_ofNatIso_iff adj e₁ e₂ (𝟭 D) d

/-- The images under `G` and `H` of the unit and the counit of an adjunction, compared through a
mate `α` of the adjunctions transported along isomorphisms of their functors: `G` carries the unit
of `adj₁` at `c` to an isomorphism iff the unit of `adj₂` at `G c` is one, and `H` the counit of
`adj₁` at `d` iff the counit of `adj₂` at `H d` is one. -/
theorem isIso_map_unit_counit_iff_of_mates_ofNatIso {C₂ : Type u₃} [Category.{v₃} C₂]
    {D₂ : Type u₄} [Category.{v₄} D₂] {F₂ F₂' : C₂ ⥤ D₂} {R₂ R₂' : D₂ ⥤ C₂} {G : C ⥤ C₂}
    {H : D ⥤ D₂} (adj₁ : F ⊣ R) (e₁ : F ≅ F') (e₂ : R ≅ R') (adj₂ : F₂ ⊣ R₂) (e₁' : F₂ ≅ F₂')
    (e₂' : R₂ ≅ R₂') (α : TwoSquare R' H G R₂') (hα : IsIso α)
    (hlam : IsIso ((mateEquiv ((adj₁.ofNatIsoLeft e₁).ofNatIsoRight e₂)
      ((adj₂.ofNatIsoLeft e₁').ofNatIsoRight e₂')).symm α)) :
    (∀ c, IsIso (G.map (adj₁.unit.app c)) ↔ IsIso (adj₂.unit.app (G.obj c))) ∧
      ∀ d, IsIso (H.map (adj₁.counit.app d)) ↔ IsIso (adj₂.counit.app (H.obj d)) :=
  ⟨fun c ↦ (isIso_map_unit_ofNatIso_iff adj₁ e₁ e₂ G c).symm.trans
      ((isIso_map_unit_iff_of_mates _ _ α hα hlam c).trans
        (isIso_unit_ofNatIso_iff adj₂ e₁' e₂' (G.obj c))),
    fun d ↦ (isIso_map_counit_ofNatIso_iff adj₁ e₁ e₂ H d).symm.trans
      ((isIso_map_counit_iff_of_mates _ _ α hα hlam d).trans
        (isIso_counit_ofNatIso_iff adj₂ e₁' e₂' (H.obj d)))⟩

end Transport

end Adjunction

end CategoryTheory
