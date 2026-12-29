/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Transposes in a square of adjunctions

Let `Li ⊣ Ri`, `Lp' ⊣ Rp'`, `Lp ⊣ Rp` and `Lj ⊣ Rj` be adjunctions with `Rp' ⋙ Ri ≅ Rj ⋙ Rp`, as for
the pullbacks and direct images of a commutative square.  A factorization of a transpose along one
side of the square is carried to the other side.

## Main results

* `CategoryTheory.Adjunction.exists_iso_map_comp_eq_of_square`: the comparison of the two sides.
* `CategoryTheory.Adjunction.isIso_map_homEquiv_symm`: when the right adjoint maps a transpose to an
  isomorphism.
* `CategoryTheory.Adjunction.epi_and_exists_comp_eq_of_isIso_homEquiv_symm`: morphisms that factor
  through the unit.

## References

* [Mac71] S. Mac Lane, *Categories for the working mathematician*, IV.7.

## Tags

adjunction, transpose, commutative square
-/

public section

namespace CategoryTheory

namespace Adjunction

/-- Let `L ⊣ R` and `L' ⊣ R'` be adjunctions with `R ≅ R'`.  Then `L' ≅ L`, compatibly with the
transposes of a morphism `X ⟶ R Y ≅ R' Y`. -/
theorem exists_iso_homEquiv_symm_comp {C D : Type*} [Category* C] [Category* D] {L L' : C ⥤ D}
    {R R' : D ⥤ C} (adj : L ⊣ R) (adj' : L' ⊣ R') (φ : R ≅ R') :
    ∃ d : L' ≅ L, ∀ {X : C} {Y : D} (u : X ⟶ R.obj Y),
      (adj'.homEquiv X Y).symm (u ≫ φ.hom.app Y) = d.hom.app X ≫ (adj.homEquiv X Y).symm u := by
  refine ⟨adj'.leftAdjointUniq (adj.ofNatIsoRight φ), fun {X Y} u ↦ ?_⟩
  obtain ⟨v, rfl⟩ := (adj.homEquiv X Y).surjective u
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_apply, homEquiv_naturality_right,
    homEquiv_leftAdjointUniq_hom_app, ← homEquiv_unit, homEquiv_ofNatIsoRight_apply]

/-- Let `Rp' ⋙ Ri ≅ Rj ⋙ Rp` be an isomorphism of composites of right adjoints.  Then
`Lp ⋙ Lj ≅ Li ⋙ Lp'`, and the transposes of a morphism `E ⟶ Ri E' ⟶ Ri Rp' E'' ≅ Rp Rj E''` under
the two composite adjunctions correspond to each other. -/
private theorem exists_iso_homEquiv_symm_square {C C' D D' : Type*} [Category* C] [Category* C']
    [Category* D] [Category* D'] {Li : C ⥤ C'} {Ri : C' ⥤ C} {Lp' : C' ⥤ D'} {Rp' : D' ⥤ C'}
    {Lp : C ⥤ D} {Rp : D ⥤ C} {Lj : D ⥤ D'} {Rj : D' ⥤ D} (adji : Li ⊣ Ri) (adjp' : Lp' ⊣ Rp')
    (adjp : Lp ⊣ Rp) (adjj : Lj ⊣ Rj) (φ : Rp' ⋙ Ri ≅ Rj ⋙ Rp) :
    ∃ d : Lp ⋙ Lj ≅ Li ⋙ Lp', ∀ {E : C} {E' : C'} {E'' : D'} {u : E ⟶ Ri.obj E'}
      {θ : E' ⟶ Rp'.obj E''} {x : Li.obj E ⟶ E'} {y : Lp'.obj E' ⟶ E''}
      {z : E ⟶ Rp.obj (Rj.obj E'')},
      adji.homEquiv _ _ x = u → adjp'.homEquiv _ _ y = θ → u ≫ Ri.map θ ≫ φ.hom.app E'' = z →
        (adjj.homEquiv _ _).symm ((adjp.homEquiv _ _).symm z) = d.hom.app E ≫ Lp'.map x ≫ y := by
  obtain ⟨d, hd⟩ := (adji.comp adjp').exists_iso_homEquiv_symm_comp (adjp.comp adjj) φ
  refine ⟨d, fun {E E' E'' u θ x y z} hx hy hz ↦ ?_⟩
  have h := hd (u ≫ Ri.map θ)
  rw [comp_homEquiv, comp_homEquiv] at h
  rw [← (Equiv.symm_apply_eq _).2 hx.symm, ← (Equiv.symm_apply_eq _).2 hy.symm, ← hz,
    ← homEquiv_naturality_left_symm, ← homEquiv_naturality_right_symm, ← Category.assoc]
  exact h

/-- Let `u : X ⟶ R Y` be an isomorphism.  If the unit at `X` is an isomorphism, then `R` maps the
transpose `L X ⟶ Y` of `u` to an isomorphism. -/
theorem isIso_map_homEquiv_symm {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) {X : C} {Y : D} (u : X ⟶ R.obj Y) (hu : IsIso u)
    (hη : IsIso (adj.unit.app X)) : IsIso (R.map ((adj.homEquiv _ _).symm u)) := by
  have h : adj.unit.app X ≫ R.map ((adj.homEquiv _ _).symm u) = u :=
    (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  exact IsIso.of_isIso_fac_left h

/-- The transpose of `E ⟶ Ri E' ⟶ Ri Rp' G ≅ Rp Rj G`, followed by the image of `γ : G ⟶ K`. -/
private theorem homEquiv_symm_square_comp_map {C C' D D' : Type*} [Category* C] [Category* C']
    [Category* D] [Category* D'] {Ri : C' ⥤ C} {Rp' : D' ⥤ C'}
    {Lp : C ⥤ D} {Rp : D ⥤ C} {Rj : D' ⥤ D}
    (adjp : Lp ⊣ Rp) (φ : Rp' ⋙ Ri ≅ Rj ⋙ Rp) {E : C} {E' : C'} {G K : D'} (u : E ⟶ Ri.obj E')
    (l : E' ⟶ Rp'.obj G) (γ : G ⟶ K) :
    (adjp.homEquiv _ _).symm (u ≫ Ri.map l ≫ φ.hom.app G) ≫ Rj.map γ =
      (adjp.homEquiv _ _).symm (u ≫ Ri.map (l ≫ Rp'.map γ) ≫ φ.hom.app K) := by
  rw [← homEquiv_naturality_right_symm]
  have h := φ.hom.naturality γ
  dsimp at h
  simp [h]

/-- If `τ ≫ s = t ≫ g`, then `t` followed by `g ≫ κ` is the transpose of `L(τ)` followed by the
transpose of `s ≫ κ`. -/
private theorem homEquiv_symm_comp_eq_map_comp {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D}
    {R : D ⥤ C} (adj : L ⊣ R) {A P A' A'' : C} {K : D} {τ : A ⟶ P} {s : P ⟶ A''} {t : A ⟶ A'}
    {g : A' ⟶ A''} {κ : A'' ⟶ R.obj K} {q : A' ⟶ R.obj K} {x : L.obj P ⟶ K}
    (h : τ ≫ s = t ≫ g) (hq : g ≫ κ = q) (hx : adj.homEquiv _ _ x = s ≫ κ) :
    (adj.homEquiv _ _).symm (t ≫ q) = L.map τ ≫ x := by
  rw [← hq, ← reassoc_of% h, ← hx, homEquiv_naturality_left_symm, Equiv.symm_apply_apply]

/-- Consider adjunctions `Li ⊣ Ri`, `Lp' ⊣ Rp'`, `Lp ⊣ Rp` and `Lj ⊣ Rj` with
`Rp' ⋙ Ri ≅ Rj ⋙ Rp`.  Let `x : Li E ⟶ E'` and `y : Lp' E' ⟶ K`, and let the adjoint of `y` factor
as `l : E' ⟶ Rp' G` followed by `Rp'(γ)`.  Let `t : Lp E ⟶ Rj G` be the transpose of
`E ⟶ Ri E' ⟶ Ri Rp' G ≅ Rp Rj G`.  If `Rj(γ) ∘ t` factors as `τ : Lp E ⟶ P` followed by
`P ⟶ Rj K` with transpose `x'`, then `Lj(τ) ≫ x'` corresponds to `Lp'(x) ≫ y`. -/
theorem exists_iso_map_comp_eq_of_square {C C' D D' : Type*} [Category* C] [Category* C']
    [Category* D] [Category* D'] {Li : C ⥤ C'} {Ri : C' ⥤ C} {Lp' : C' ⥤ D'} {Rp' : D' ⥤ C'}
    {Lp : C ⥤ D} {Rp : D ⥤ C} {Lj : D ⥤ D'} {Rj : D' ⥤ D} (adji : Li ⊣ Ri) (adjp' : Lp' ⊣ Rp')
    (adjp : Lp ⊣ Rp) (adjj : Lj ⊣ Rj) (φ : Rp' ⋙ Ri ≅ Rj ⋙ Rp)
    {E : C} {E' : C'} {G K : D'} {P P' : D} {x : Li.obj E ⟶ E'} {y : Lp'.obj E' ⟶ K}
    {l : E' ⟶ Rp'.obj G} {γ : G ⟶ K} (hl : l ≫ Rp'.map γ = adjp'.homEquiv _ _ y)
    {τ : Lp.obj E ⟶ P} {s : P ⟶ P'} {g : Rj.obj G ⟶ P'} {κ : P' ⟶ Rj.obj K} {x' : Lj.obj P ⟶ K}
    (h : τ ≫ s = (adjp.homEquiv _ _).symm (adji.homEquiv _ _ x ≫ Ri.map l ≫ φ.hom.app G) ≫ g)
    (hg : g ≫ κ = Rj.map γ) (hx' : adjj.homEquiv _ _ x' = s ≫ κ) :
    ∃ d : Lp ⋙ Lj ≅ Li ⋙ Lp', Lj.map τ ≫ x' = d.hom.app E ≫ Lp'.map x ≫ y := by
  obtain ⟨d, hd⟩ := exists_iso_homEquiv_symm_square adji adjp' adjp adjj φ
  refine ⟨d, ?_⟩
  rw [← adjj.homEquiv_symm_comp_eq_map_comp h hg hx', adjp.homEquiv_symm_square_comp_map φ, hl]
  exact hd rfl rfl rfl

/-- Let `π : X ⟶ R Y` be a morphism whose transpose `L X ⟶ Y` is an isomorphism, and let the unit at
`X` be an epimorphism.  Then `π` is an epimorphism, and every morphism that factors through the unit
at `X` factors through `π`. -/
theorem epi_and_exists_comp_eq_of_isIso_homEquiv_symm {C D : Type*}
    [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {X N : C} {Y : D}
    (π : X ⟶ R.obj Y) (hπ : IsIso ((adj.homEquiv _ _).symm π)) (h : Epi (adj.unit.app X))
    (μ : R.obj (L.obj X) ⟶ N) : Epi π ∧ ∃ μ' : R.obj Y ⟶ N, π ≫ μ' = adj.unit.app X ≫ μ := by
  obtain ⟨π', rfl⟩ := (adj.homEquiv _ _).surjective π
  rw [Equiv.symm_apply_apply] at hπ
  rw [Adjunction.homEquiv_unit]
  refine ⟨inferInstance, R.map (inv π') ≫ μ, ?_⟩
  rw [Category.assoc, ← R.map_comp_assoc, IsIso.hom_inv_id, R.map_id, Category.id_comp]

end Adjunction

namespace Functor

/-- If `x ≫ y ≫ z = d ≫ a ≫ b` and `H` maps `x`, `y`, `d`, `a` and `b` to isomorphisms, then it maps
`z` to an isomorphism. -/
theorem isIso_map_of_comp_eq {C D : Type*} [Category* C] [Category* D] (H : C ⥤ D)
    {X₀ X₁ X₂ X₃ Y₁ Y₂ : C} {x : X₀ ⟶ X₁} {y : X₁ ⟶ X₂} {z : X₂ ⟶ X₃} {d : X₀ ⟶ Y₁} {a : Y₁ ⟶ Y₂}
    {b : Y₂ ⟶ X₃} (h : x ≫ y ≫ z = d ≫ a ≫ b) (hx : IsIso (H.map x)) (hy : IsIso (H.map y))
    (hd : IsIso (H.map d)) (ha : IsIso (H.map a)) (hb : IsIso (H.map b)) : IsIso (H.map z) := by
  have h' := congrArg H.map h
  simp only [Functor.map_comp] at h'
  have : IsIso (H.map x ≫ H.map y ≫ H.map z) := h' ▸ inferInstance
  have := IsIso.of_isIso_comp_left (H.map x) (H.map y ≫ H.map z)
  exact IsIso.of_isIso_comp_left (H.map y) (H.map z)

end Functor

end CategoryTheory
