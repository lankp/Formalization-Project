/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# The unit and counit squares of a pair of mates

For adjunctions `adj₁ : L₁ ⊣ R₁`, `adj₂ : L₂ ⊣ R₂` and a 2-cell `α : R₁ ⋙ G ⟶ H ⋙ R₂` with left
mate `λ = (mateEquiv adj₁ adj₂).symm α`, the units and counits satisfy
`G(η₁) ≫ α L₁ = η₂ G ≫ R₂(λ)` and `L₂(α) ≫ ε₂ H = λ R₁ ≫ H(ε₁)` (Mathlib's `unit_mateEquiv_symm`,
`mateEquiv_counit_symm`).  `Adjunction.MateUnitCounitSquares` bundles the two squares as a
structure with one field per square (`unit_comp`, `counit_comp`), so that an instance of it at
concrete adjunctions takes every category structure from the types of the adjunctions and of `α`.

## Main definitions

* `CategoryTheory.Adjunction.MateUnitCounitSquares adj₁ adj₂ α`: the two squares.

## Main results

* `CategoryTheory.Adjunction.mateUnitCounitSquares`: they hold.
* `CategoryTheory.Adjunction.MateUnitCounitSquares.prop_map_unit_app_iff`,
  `…prop_map_counit_app_iff`: if the mates are invertible, the two units, respectively the two
  counits, have the same properties.
* `CategoryTheory.Adjunction.map_unit_comp_hom_app_of_conjugateEquiv`: for composable adjunctions
  with `L₁ ⋙ L₂ ≅ 𝟭` and the conjugate isomorphism `R₂ ⋙ R₁ ≅ 𝟭`, the two maps `R₁ M ⟶ N` given by a
  morphism `L₂ M ⟶ N` agree.
* `CategoryTheory.conjugateEquiv_eq_iff_homEquiv`: conjugate 2-cells in terms of the bijections of
  the two adjunctions on morphisms.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  Lemma 7.4 (`lem:morph_adj`) and Remark 10.7 (`rem:ff_descent`).
-/

@[expose] public section

namespace CategoryTheory.Adjunction

variable {C D E F : Type*} [Category C] [Category D] [Category E] [Category F]
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}

/-- **The unit and counit squares of the mates `α` and `(mateEquiv adj₁ adj₂).symm α`**, for
`α : R₁ ⋙ G ⟶ H ⋙ R₂` with left mate `λ`. -/
structure MateUnitCounitSquares (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare R₁ H G R₂) :
    Prop where
  /-- The unit square: `G(η₁_c) ≫ α_{L₁c} = η₂_{Gc} ≫ R₂(λ_c)`. -/
  unit_comp (c : C) : G.map (adj₁.unit.app c) ≫ α.app (L₁.obj c) =
    adj₂.unit.app (G.obj c) ≫ R₂.map (((mateEquiv adj₁ adj₂).symm α).app c)
  /-- The counit square: `L₂(α_d) ≫ ε₂_{Hd} = λ_{R₁d} ≫ H(ε₁_d)`. -/
  counit_comp (d : D) : L₂.map (α.app d) ≫ adj₂.counit.app (H.obj d) =
    ((mateEquiv adj₁ adj₂).symm α).app (R₁.obj d) ≫ H.map (adj₁.counit.app d)

/-- The unit and counit squares of a pair of mates commute (Mathlib's `unit_mateEquiv_symm` and
`mateEquiv_counit_symm`). -/
theorem mateUnitCounitSquares (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare R₁ H G R₂) :
    MateUnitCounitSquares adj₁ adj₂ α :=
  ⟨fun c ↦ unit_mateEquiv_symm adj₁ adj₂ α c, fun d ↦ mateEquiv_counit_symm adj₁ adj₂ α d⟩

namespace MateUnitCounitSquares

variable {adj₁ : L₁ ⊣ R₁} {adj₂ : L₂ ⊣ R₂} {α : TwoSquare R₁ H G R₂}

/-- If `α` and its left mate `λ` are invertible at the objects of the unit square, then `G(η₁)` and
`η₂` have the same properties, for every property of morphisms invariant under isomorphisms. -/
theorem prop_map_unit_app_iff (h : MateUnitCounitSquares adj₁ adj₂ α) (W : MorphismProperty E)
    [W.RespectsIso] (c : C) (hα : IsIso (α.app (L₁.obj c)))
    (hl : IsIso (((mateEquiv adj₁ adj₂).symm α).app c)) :
    W (G.map (adj₁.unit.app c)) ↔ W (adj₂.unit.app (G.obj c)) := by
  rw [← W.cancel_right_of_respectsIso _ (α.app (L₁.obj c)), h.unit_comp,
    W.cancel_right_of_respectsIso]

/-- If `α` and its left mate `λ` are invertible at the objects of the counit square, then `H(ε₁)`
and `ε₂` have the same properties, for every property of morphisms invariant under isomorphisms. -/
theorem prop_map_counit_app_iff (h : MateUnitCounitSquares adj₁ adj₂ α) (W : MorphismProperty F)
    [W.RespectsIso] (d : D) (hα : IsIso (α.app d))
    (hl : IsIso (((mateEquiv adj₁ adj₂).symm α).app (R₁.obj d))) :
    W (H.map (adj₁.counit.app d)) ↔ W (adj₂.counit.app (H.obj d)) := by
  rw [← W.cancel_left_of_respectsIso (((mateEquiv adj₁ adj₂).symm α).app (R₁.obj d)),
    ← h.counit_comp, W.cancel_left_of_respectsIso]

end MateUnitCounitSquares

/-- Let `L₁ ⊣ R₁` and `L₂ ⊣ R₂`, and let `c : L₁ ⋙ L₂ ≅ 𝟭` be conjugate to `s : R₂ ⋙ R₁ ≅ 𝟭`.  For
`φ : L₂ M ⟶ N`, the image under `R₁` of the morphism `M ⟶ R₂ N` adjoint to `φ`, followed by `s`, is
`R₁ M ≅ L₂ L₁ R₁ M ⟶ L₂ M ⟶ N`. -/
theorem map_unit_comp_hom_app_of_conjugateEquiv {C D : Type*} [Category* C] [Category* D]
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ C} {R₂ : C ⥤ D} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (c : L₁ ⋙ L₂ ≅ 𝟭 C) (s : R₂ ⋙ R₁ ≅ 𝟭 C)
    (h : conjugateEquiv Adjunction.id (adj₁.comp adj₂) c.hom = s.inv) (M : D) {N : C}
    (φ : L₂.obj M ⟶ N) :
    R₁.map (adj₂.unit.app M ≫ R₂.map φ) ≫ s.hom.app N =
      c.inv.app (R₁.obj M) ≫ L₂.map (adj₁.counit.app M) ≫ φ := by
  let x : R₁.obj M ⟶ N := c.inv.app (R₁.obj M) ≫ L₂.map (adj₁.counit.app M) ≫ φ
  have hx : L₂.map (L₁.map x) ≫ c.hom.app N = L₂.map (adj₁.counit.app M) ≫ φ :=
    (c.hom.naturality x).trans (Iso.hom_inv_id_app_assoc c (R₁.obj M) _)
  have hs : s.inv.app N = adj₁.unit.app N ≫ R₁.map (adj₂.unit.app (L₁.obj N)) ≫
      R₁.map (R₂.map (c.hom.app N)) := by
    rw [← h]
    simp [conjugateEquiv_apply_app]
  have key : x ≫ s.inv.app N = R₁.map (adj₂.unit.app M ≫ R₂.map φ) := by
    have h₁ {Z : C} (g : R₁.obj (L₁.obj N) ⟶ Z) : x ≫ adj₁.unit.app N ≫ g =
        adj₁.unit.app (R₁.obj M) ≫ R₁.map (L₁.map x) ≫ g := adj₁.unit.naturality_assoc x g
    have h₂ {Z : D} (g : R₂.obj (L₂.obj (L₁.obj N)) ⟶ Z) :
        L₁.map x ≫ adj₂.unit.app (L₁.obj N) ≫ g =
          adj₂.unit.app (L₁.obj (R₁.obj M)) ≫ R₂.map (L₂.map (L₁.map x)) ≫ g :=
      adj₂.unit.naturality_assoc (L₁.map x) g
    have h₃ {Z : D} (g : R₂.obj (L₂.obj M) ⟶ Z) : adj₁.counit.app M ≫ adj₂.unit.app M ≫ g =
        adj₂.unit.app (L₁.obj (R₁.obj M)) ≫ R₂.map (L₂.map (adj₁.counit.app M)) ≫ g :=
      adj₂.unit.naturality_assoc (adj₁.counit.app M) g
    rw [hs, h₁, ← R₁.map_comp, ← R₁.map_comp, h₂, ← R₂.map_comp, hx, R₂.map_comp, ← h₃,
      R₁.map_comp, adj₁.right_triangle_components_assoc]
  rw [← key, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id x

/-- If an isomorphism `α` of left adjoints is conjugate to `β⁻¹`, then `α⁻¹` is conjugate to
`β`.  AxiomMath has this as `Stacks.CategoryTheory.conjugateEquiv_inv_of_hom`, which the modules on
Mathlib alone cannot import. -/
theorem conjugateEquiv_inv_eq_hom {C D : Type*} [Category* C] [Category* D] {L L' : C ⥤ D}
    {R R' : D ⥤ C} (adj : L ⊣ R) (adj' : L' ⊣ R') {α : L' ≅ L} {β : R' ≅ R}
    (h : conjugateEquiv adj adj' α.hom = β.inv) : conjugateEquiv adj' adj α.inv = β.hom :=
  congrArg Iso.hom (congrArg Iso.symm (Iso.ext h : conjugateIsoEquiv adj adj' α = β.symm))

/-- For a family of adjunctions `L i ⊣ R i` and `i = j`, the isomorphisms `L i ≅ L j` and
`R j ≅ R i` given by the equality are conjugate. -/
theorem conjugateEquiv_eqToHom {C D ι : Type*} [Category* C] [Category* D] {L : ι → C ⥤ D}
    {R : ι → D ⥤ C} (adj : ∀ i, L i ⊣ R i) {i j : ι} (e : i = j) :
    conjugateEquiv (adj j) (adj i) (eqToHom (congrArg L e)) = eqToHom (congrArg R e.symm) := by
  subst e
  exact conjugateEquiv_id _

/-- Let `a` and `b` be adjunctions `L ⊣ R`.  If the conjugate of `𝟙 L` for the pair `(a, b)` is the
one for `(a, a)`, that is `𝟙 R`, then `a` and `b` have the same unit. -/
theorem unit_eq_of_conjugateEquiv_eq {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D}
    {R : D ⥤ C} (a b : L ⊣ R) (h : conjugateEquiv a b (𝟙 L) = conjugateEquiv a a (𝟙 L)) :
    a.unit = b.unit := by
  refine NatTrans.ext (funext fun A ↦ ?_)
  have h₃ := unit_conjugateEquiv a b (𝟙 _) A
  rw [h, conjugateEquiv_id, NatTrans.id_app, NatTrans.id_app, CategoryTheory.Functor.map_id] at h₃
  exact (Category.comp_id _).symm.trans (h₃.trans (Category.comp_id _))

end CategoryTheory.Adjunction

namespace CategoryTheory

/-- For adjunctions `L₁ ⊣ R₁` and `L₂ ⊣ R₂`, the 2-cells `α : L₂ ⟶ L₁` and `β : R₁ ⟶ R₂` are
conjugate if and only if the bijections `Hom(L₁ c, d) ≃ Hom(c, R₁ d)` and
`Hom(L₂ c, d) ≃ Hom(c, R₂ d)` carry composition with `α` to composition with `β`. -/
theorem conjugateEquiv_eq_iff_homEquiv {C D : Type*} [Category* C] [Category* D] {L₁ L₂ : C ⥤ D}
    {R₁ R₂ : D ⥤ C}
    (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁) (β : R₁ ⟶ R₂) :
    conjugateEquiv a₁ a₂ α = β ↔
      ∀ (c : C) (d : D) (u : L₁.obj c ⟶ d),
        a₂.homEquiv c d (α.app c ≫ u) = a₁.homEquiv c d u ≫ β.app d := by
  constructor
  · rintro rfl c d u
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, R₂.map_comp, ← Category.assoc,
      ← unit_conjugateEquiv a₁ a₂ α c, Category.assoc, Category.assoc, NatTrans.naturality]
  · intro h
    ext d
    have := h (R₁.obj d) d (a₁.counit.app d)
    simpa [Adjunction.homEquiv_unit, conjugateEquiv_apply_app] using this

end CategoryTheory
