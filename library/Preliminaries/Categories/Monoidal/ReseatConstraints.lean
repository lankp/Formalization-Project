/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/ReseatConstraints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.Reseat

/-!
# The constraints of a re-seated monoidal structure

`CategoryTheory.MonoidalCategory.reseat` transports a monoidal structure to a prescribed tensor
bifunctor `T` and unit `U`. Its associator, unitors and braiding are those of the given structure
conjugated by `CategoryTheory.MonoidalCategory.reseatIso`, so that coherence equations pass from one
structure to the other. -/

@[expose] public section

universe v u

namespace CategoryTheory.MonoidalCategory

open Category

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T : C ⥤ C ⥤ C} {U : C}

/-- The associator of the re-seated structure is the given one, conjugated by `reseatIso`. -/
lemma reseat_associator_whisker (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U) (X Y Z : C) :
    (@MonoidalCategoryStruct.associator C _ (reseat e ε).toMonoidalCategoryStruct X Y Z).hom =
      (reseatIso e ((T.obj X).obj Y) Z).inv ≫ (reseatIso e X Y).inv ▷ Z ≫ (α_ X Y Z).hom ≫
        X ◁ (reseatIso e Y Z).hom ≫ (reseatIso e X ((T.obj Y).obj Z)).hom := by
  change (((reseatIso e ((T.obj X).obj Y) Z).symm ≪≫ ((reseatIso e X Y).symm ⊗ᵢ Iso.refl Z)) ≪≫
      α_ X Y Z ≪≫ ((Iso.refl X ⊗ᵢ reseatIso e Y Z) ≪≫
        reseatIso e X ((T.obj Y).obj Z))).hom = _
  simp

/-- The right unitor of the re-seated structure is the given one, conjugated by `reseatIso` and the
comparison `ε` of units. -/
lemma reseat_rightUnitor (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U) (X : C) :
    (@MonoidalCategoryStruct.rightUnitor C _ (reseat e ε).toMonoidalCategoryStruct X).hom =
      (reseatIso e X U).inv ≫ X ◁ ε.inv ≫ (ρ_ X).hom := by
  change (((reseatIso e X U).symm ≪≫ (Iso.refl X ⊗ᵢ ε.symm)) ≪≫ ρ_ X).hom = _
  simp

/-- The left unitor of the re-seated structure is the given one, conjugated by `reseatIso` and the
comparison `ε` of units. -/
lemma reseat_leftUnitor (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U) (X : C) :
    (@MonoidalCategoryStruct.leftUnitor C _ (reseat e ε).toMonoidalCategoryStruct X).hom =
      (reseatIso e U X).inv ≫ ε.inv ▷ X ≫ (λ_ X).hom := by
  change (((reseatIso e U X).symm ≪≫ (ε.symm ⊗ᵢ Iso.refl X)) ≪≫ λ_ X).hom = _
  simp

/-- The braiding of `reseatBraided` is the given one, conjugated by `reseatIso`. -/
lemma reseat_braiding [BraidedCategory C] (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U) (X Y : C) :
    (@BraidedCategory.braiding C _ (reseat e ε) (reseatBraided e ε) X Y).hom =
      (reseatIso e X Y).inv ≫ (β_ X Y).hom ≫ (reseatIso e Y X).hom :=
  (𝟭 C).map_preimage _

/-- The braiding of `reseatSymmetric` is the given one, conjugated by `reseatIso`. -/
lemma reseatSymmetric_braiding [SymmetricCategory C] (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U)
    (X Y : C) :
    (@BraidedCategory.braiding C _ (reseat e ε) (reseatSymmetric e ε).toBraidedCategory X Y).hom =
      (reseatIso e X Y).inv ≫ (β_ X Y).hom ≫ (reseatIso e Y X).hom :=
  reseat_braiding e ε X Y

/-- An associativity equation for morphisms `m`, `n`, `p`, `q` out of tensor products holds in the
re-seated structure if it holds in the given one for their composites with `reseatIso`. -/
lemma reseat_associator_comp (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U) {X Y Z XY YZ W W' : C}
    (m : (T.obj X).obj Y ⟶ XY) (n : (T.obj Y).obj Z ⟶ YZ) (p : (T.obj XY).obj Z ⟶ W)
    (q : (T.obj X).obj YZ ⟶ W') (a : W ⟶ W')
    (h : ((reseatIso e X Y).hom ≫ m) ▷ Z ≫ ((reseatIso e XY Z).hom ≫ p) ≫ a =
      (α_ X Y Z).hom ≫ X ◁ ((reseatIso e Y Z).hom ≫ n) ≫ ((reseatIso e X YZ).hom ≫ q)) :
    letI := reseat e ε
    m ▷ Z ≫ p ≫ a = (α_ X Y Z).hom ≫ X ◁ n ≫ q := by
  change (T.map m).app Z ≫ p ≫ a =
    (@MonoidalCategoryStruct.associator C _ (reseat e ε).toMonoidalCategoryStruct X Y Z).hom ≫
      (T.obj X).map n ≫ q
  rw [reseat_associator_whisker e ε X Y Z, reseat_whiskerRight e m Z, reseat_whiskerLeft e X n]
  simp only [comp_whiskerRight, whiskerLeft_comp, assoc, Iso.hom_inv_id_assoc] at h ⊢
  rw [← h]
  simp

/-- A commutativity equation for morphisms out of tensor products holds in the re-seated structure
if it holds in the given one for their composites with `reseatIso`. -/
lemma reseat_braiding_comp [BraidedCategory C] (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U)
    {X Y P P' : C} (c : (T.obj X).obj Y ⟶ P) (c' : (T.obj Y).obj X ⟶ P') (b : P ⟶ P')
    (h : (β_ X Y).hom ≫ (reseatIso e Y X).hom ≫ c' = ((reseatIso e X Y).hom ≫ c) ≫ b) :
    (@BraidedCategory.braiding C _ (reseat e ε) (reseatBraided e ε) X Y).hom ≫ c' = c ≫ b := by
  rw [reseat_braiding e ε X Y]
  simp only [assoc] at h ⊢
  rw [h, Iso.inv_hom_id_assoc]

/-- `reseat_braiding_comp` for `reseatSymmetric`. -/
lemma reseatSymmetric_braiding_comp [SymmetricCategory C] (e : curriedTensor C ≅ T)
    (ε : 𝟙_ C ≅ U) {X Y P P' : C} (c : (T.obj X).obj Y ⟶ P) (c' : (T.obj Y).obj X ⟶ P')
    (b : P ⟶ P')
    (h : (β_ X Y).hom ≫ (reseatIso e Y X).hom ≫ c' = ((reseatIso e X Y).hom ≫ c) ≫ b) :
    (@BraidedCategory.braiding C _ (reseat e ε) (reseatSymmetric e ε).toBraidedCategory X Y).hom ≫
        c' = c ≫ b := by
  exact reseat_braiding_comp e ε c c' b h

/-- `reseat_associator_comp`, with the composites with `reseatIso` given by equations. -/
lemma reseat_associator_comp_of_eq (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U)
    {X Y Z XY YZ W W' : C} {m : (T.obj X).obj Y ⟶ XY} {n : (T.obj Y).obj Z ⟶ YZ}
    {p : (T.obj XY).obj Z ⟶ W} {q : (T.obj X).obj YZ ⟶ W'} (a : W ⟶ W')
    {m' : X ⊗ Y ⟶ XY} {n' : Y ⊗ Z ⟶ YZ} {p' : XY ⊗ Z ⟶ W} {q' : X ⊗ YZ ⟶ W'}
    (hm : (reseatIso e X Y).hom ≫ m = m') (hn : (reseatIso e Y Z).hom ≫ n = n')
    (hp : (reseatIso e XY Z).hom ≫ p = p') (hq : (reseatIso e X YZ).hom ≫ q = q')
    (h : m' ▷ Z ≫ p' ≫ a = (α_ X Y Z).hom ≫ X ◁ n' ≫ q') :
    letI := reseat e ε
    m ▷ Z ≫ p ≫ a = (α_ X Y Z).hom ≫ X ◁ n ≫ q :=
  reseat_associator_comp e ε m n p q a (by rw [hm, hn, hp, hq]; exact h)

/-- `reseatSymmetric_braiding_comp`, with the composites with `reseatIso` given by equations. -/
lemma reseatSymmetric_braiding_comp_of_eq [SymmetricCategory C] (e : curriedTensor C ≅ T)
    (ε : 𝟙_ C ≅ U) {X Y P P' : C} {c : (T.obj X).obj Y ⟶ P} {c' : (T.obj Y).obj X ⟶ P'}
    (b : P ⟶ P') {d : X ⊗ Y ⟶ P} {d' : Y ⊗ X ⟶ P'}
    (hc : (reseatIso e X Y).hom ≫ c = d) (hc' : (reseatIso e Y X).hom ≫ c' = d')
    (h : (β_ X Y).hom ≫ d' = d ≫ b) :
    (@BraidedCategory.braiding C _ (reseat e ε) (reseatSymmetric e ε).toBraidedCategory X Y).hom ≫
        c' = c ≫ b :=
  reseatSymmetric_braiding_comp e ε c c' b (by rw [hc', hc]; exact h)

/-- A right unitality equation holds in the re-seated structure if it holds in the given one for the
composite with `reseatIso`. -/
lemma reseat_rightUnitor_comp (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U) {X P : C}
    (c : (T.obj X).obj U ⟶ P) (r : P ⟶ X)
    (h : (reseatIso e X U).hom ≫ c ≫ r = X ◁ ε.inv ≫ (ρ_ X).hom) :
    letI := reseat e ε
    (ρ_ X).hom = c ≫ r := by
  rw [reseat_rightUnitor e ε X, ← h, Iso.inv_hom_id_assoc]

/-- A left unitality equation holds in the re-seated structure if it holds in the given one for the
composite with `reseatIso`. -/
lemma reseat_leftUnitor_comp (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U) {X P : C}
    (c : (T.obj U).obj X ⟶ P) (r : P ⟶ X)
    (h : (reseatIso e U X).hom ≫ c ≫ r = ε.inv ▷ X ≫ (λ_ X).hom) :
    letI := reseat e ε
    (λ_ X).hom = c ≫ r := by
  rw [reseat_leftUnitor e ε X, ← h, Iso.inv_hom_id_assoc]

/-- `reseat_rightUnitor_comp`, with the composite with `reseatIso` given by an equation. -/
lemma reseat_rightUnitor_comp_of_eq (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U) {X P : C}
    {c : (T.obj X).obj U ⟶ P} (r : P ⟶ X) {d : X ⊗ U ⟶ P}
    (hc : (reseatIso e X U).hom ≫ c = d)
    (h : d ≫ r = X ◁ ε.inv ≫ (ρ_ X).hom) :
    letI := reseat e ε
    (ρ_ X).hom = c ≫ r :=
  reseat_rightUnitor_comp e ε c r (by rw [← assoc, hc]; exact h)

/-- `reseat_leftUnitor_comp`, with the composite with `reseatIso` given by an equation. -/
lemma reseat_leftUnitor_comp_of_eq (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U) {X P : C}
    {c : (T.obj U).obj X ⟶ P} (r : P ⟶ X) {d : U ⊗ X ⟶ P}
    (hc : (reseatIso e U X).hom ≫ c = d)
    (h : d ≫ r = ε.inv ▷ X ≫ (λ_ X).hom) :
    letI := reseat e ε
    (λ_ X).hom = c ≫ r :=
  reseat_leftUnitor_comp e ε c r (by rw [← assoc, hc]; exact h)

/-- The right unitor of the re-seated structure from a right unitality axiom of the given one. -/
lemma reseat_rightUnitor_comp_of_unitality (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U) {X P : C}
    {c : (T.obj X).obj U ⟶ P} (r : P ⟶ X) {d : X ⊗ U ⟶ P}
    (hc : (reseatIso e X U).hom ≫ c = d)
    (h : (ρ_ X).hom = X ◁ ε.hom ≫ d ≫ r) :
    letI := reseat e ε
    (ρ_ X).hom = c ≫ r :=
  reseat_rightUnitor_comp_of_eq e ε r hc (by rw [h, whiskerLeft_inv_hom_assoc])

/-- The left unitor of the re-seated structure from a left unitality axiom of the given one. -/
lemma reseat_leftUnitor_comp_of_unitality (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U) {X P : C}
    {c : (T.obj U).obj X ⟶ P} (r : P ⟶ X) {d : U ⊗ X ⟶ P}
    (hc : (reseatIso e U X).hom ≫ c = d)
    (h : (λ_ X).hom = ε.hom ▷ X ≫ d ≫ r) :
    letI := reseat e ε
    (λ_ X).hom = c ≫ r :=
  reseat_leftUnitor_comp_of_eq e ε r hc (by rw [h, inv_hom_whiskerRight_assoc])

end CategoryTheory.MonoidalCategory

end
