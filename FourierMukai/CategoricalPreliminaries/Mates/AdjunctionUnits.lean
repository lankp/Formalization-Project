/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CategoricalPreliminaries.Mates.Calculus
public import FourierMukai.Tags.Attribute
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Tactic.TFAE

/-!
# Units and counits of an adjunction; adjoint equivalences

This file formalizes two categorical statements of
E. Guisado Villalgordo and P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*
(GL26):

* **Lemma C.1** (`cmp:lem:units`) and **Remark C.2**, the torsor remark after it;
* **Lemma-Definition 7.10** (`def:adj_equiv`), the equivalence of the four conditions
  defining an adjoint equivalence.

## Main results
For Lemma C.1, with `adj : F ⊣ G` (in `Cat`, except where stated):

* (1) `Adjunction.twist adj β`: for `β : G ≅ G` the pair
  `(adj.unit ≫ whiskerLeft F β.hom, whiskerRight β.inv F ≫ adj.counit)`, i.e.
  `((βF) ∘ η, ε ∘ (Fβ⁻¹))`, is again an adjunction `F ⊣ G`
  (`Adjunction.twist_unit`, `Adjunction.twist_counit`); the same in an arbitrary
  bicategory is `Bicategorical.twist`;
* (2) `Adjunction.unitsComparison adj adj'` is `β = (Gε) ∘ (η'G)`; it is
  Mathlib's conjugate `conjugateEquiv adj adj' (𝟙 F)` of `id_F`
  (`unitsComparison_eq_conjugateEquiv`), hence invertible by Lemma 7.11 (1)
  (`unitsComparisonIso`); for every `γ : G ≅ G` the two formulas
  `η' = (γF) ∘ η` and `ε' = ε ∘ (Fγ⁻¹)` are each equivalent to `γ = β`
  (`unit_eq_iff`, `counit_eq_iff`), so they are equivalent to each other
  and `β` is the unique automorphism satisfying them.  The headline statement is
  `FourierMukai.CategoricalPreliminaries.unitsComparisonIso_spec`.
* Remark C.5, the criteria for full faithfulness do not depend on the adjunction data:
  `Adjunction.isIso_unit_iff_of_adjunction`, `Adjunction.isIso_counit_iff_of_adjunction`.
* Remark C.2, the torsor remark after Lemma C.1: `twist` is an action of `Aut(G)` (`twist_refl`,
  `twist_trans`), and it is simply transitive (`existsUnique_twist_eq`); dually `twistLeft`
  is a simply transitive action of `Aut(F)` (`twistLeft_trans`, `existsUnique_twistLeft_eq`);
  the two actions commute (`twist_twistLeft`, and `Bicategorical.twist_twistLeft` in a
  bicategory).  The anti-isomorphism `Aut(F) ≅ Aut(G)ᵒᵖ` by conjugates is in
  `FourierMukai/CategoricalPreliminaries/Mates/AdjointEquivalenceBicategory.lean`.

For Lemma-Definition 7.10:

* `RepresentablyFullyFaithful F` is the footnote's notion in `Cat`: postcomposition
  `(D ⥤ C) ⥤ (D ⥤ C')` is full and faithful for every category `D` (in fixed universes
  `w, w'`).  By `representablyFullyFaithful_iff` this is equivalent to `F` being full and
  faithful, in every pair of universes.
* `representablyFullyFaithful_left_iff_isIso_unit`,
  `representablyFullyFaithful_right_iff_isIso_counit`: full faithfulness of an adjoint in terms of
  the unit and the counit.
* `FourierMukai.CategoricalPreliminaries.adjunction_isEquivalence_tfae`: for `adj : F ⊣ G` the four
  conditions `F.IsEquivalence`, `G.IsEquivalence`,
  `RepresentablyFullyFaithful F ∧ RepresentablyFullyFaithful G`,
  `IsIso adj.unit ∧ IsIso adj.counit` are equivalent (`List.TFAE`).

## Implementation notes
* **Ambient 2-category.**  [GL26] states both results in an arbitrary 2-category `𝒯`.
  Part (1) of Lemma C.1 is proved in that generality here, for an arbitrary Mathlib
  bicategory (`FourierMukai.CategoricalPreliminaries.Bicategorical.twist`; a strict 2-category is a
  special case), and part (2) in
  `FourierMukai/CategoricalPreliminaries/Mates/AdjunctionUnitsBicategory.lean`
  (`FourierMukai.CategoricalPreliminaries.Bicategorical.unitsComparisonIso_spec`), with the instance
  `𝒯 = Triang` ("in particular this holds in `Triang`") there as
  `FourierMukai.CategoricalPreliminaries.Triang.twist_and_unitsComparisonIso_spec`.  The torsor
  remark and Lemma-Definition 7.10 are proved here for `𝒯 = Cat`, with Mathlib functors and natural
  transformations; Lemma-Definition 7.10 in an arbitrary bicategory (with the representable
  2-functors `𝒯(D, -)`) and in `Triang` is in
  `FourierMukai/CategoricalPreliminaries/Mates/AdjointEquivalenceBicategory.lean`.
* In 7.10 "representably fully faithful" quantifies over categories `D` in one pair of
  universes `(w, w')`; the equivalence with full faithfulness holds for every choice.

## Mathlib

`Adjunction.ext` (an adjunction is determined by its unit),
`conjugateEquiv`/`conjugateEquiv_apply_app`/`conjugateEquiv_iso`,
`Functor.FullyFaithful.whiskeringRight`, `Adjunction.fullyFaithfulLOfIsIsoUnit`,
`Adjunction.fullyFaithfulROfIsIsoCounit`, `Adjunction.unit_isIso_of_L_fully_faithful`,
`Adjunction.counit_isIso_of_R_fully_faithful`, `Adjunction.toEquivalence`,
`Adjunction.isEquivalence_left_of_isEquivalence_right` and its dual.  No assumption is made.

## References

* [GL26, Lemma-Definition 7.10, Lemma C.1, Remarks C.2 and C.5]
-/

@[expose] public section

namespace FourierMukai.CategoricalPreliminaries

open CategoryTheory CategoryTheory.Functor

universe w w' v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} {C' : Type u₂} [Category.{v₁} C] [Category.{v₂} C']

/-! ### Lemma C.1 (1): twisting by an automorphism of the right adjoint -/

namespace Adjunction

variable {F : C ⥤ C'} {G : C' ⥤ C}

/-- **Lemma C.1 (1)** (`cmp:lem:units`).  If `F ⊣ G` with unit `η` and counit `ε`, and
`β : G ≅ G`, then `F ⊣ G` with unit `(βF) ∘ η` and counit `ε ∘ (Fβ⁻¹)`.  In Mathlib's
diagrammatic notation the unit is `η ≫ whiskerLeft F β.hom` and the counit is
`whiskerRight β.inv F ≫ ε`. -/
@[simps, paper GL26 "cmp:lem:units" "for functors, (1)"]
def twist (adj : F ⊣ G) (β : G ≅ G) : F ⊣ G where
  unit := adj.unit ≫ whiskerLeft F β.hom
  counit := whiskerRight β.inv F ≫ adj.counit
  left_triangle_components X := by
    simp only [Functor.comp_obj, Functor.id_obj, NatTrans.comp_app, whiskerLeft_app,
      whiskerRight_app]
    rw [F.map_comp, Category.assoc, ← F.map_comp_assoc (β.hom.app _), Iso.hom_inv_id_app,
      F.map_id, Category.id_comp, adj.left_triangle_components]
  right_triangle_components Y := by
    simp only [Functor.comp_obj, Functor.id_obj, NatTrans.comp_app, whiskerLeft_app,
      whiskerRight_app]
    have h := β.hom.naturality (adj.counit.app Y)
    have hβ := β.hom.naturality (F.map (β.inv.app Y))
    have h' := adj.unit.naturality (β.inv.app Y)
    simp only [Functor.comp_obj, Functor.id_obj, Functor.id_map, Functor.comp_map] at h hβ h'
    simp only [Functor.map_comp, Category.assoc]
    rw [← reassoc_of% hβ, ← h, ← reassoc_of% h', adj.right_triangle_components_assoc,
      Iso.inv_hom_id_app]

/-! ### Lemma C.1 (2): comparison of two unit/counit pairs -/

/-- The comparison `β = (Gε) ∘ (η'G) : G ⇒ G` for two adjunction structures `adj = (η, ε)` and
`adj' = (η', ε')` on `F ⊣ G` (Lemma C.1 (2), `cmp:lem:units`). -/
@[simps]
def unitsComparison (adj adj' : F ⊣ G) : G ⟶ G where
  app Y := adj'.unit.app (G.obj Y) ≫ G.map (adj.counit.app Y)
  naturality Y Y' f := by
    have h₁ := adj'.unit.naturality (G.map f)
    have h₂ := adj.counit.naturality f
    simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at h₁ h₂
    rw [reassoc_of% h₁, ← G.map_comp, Category.assoc, ← G.map_comp, h₂]

/-- `unitsComparison adj adj'` is the conjugate of `𝟙 F` with respect to `adj` and `adj'`
(Lemma C.1 (2)). -/
theorem unitsComparison_eq_conjugateEquiv (adj adj' : F ⊣ G) :
    unitsComparison adj adj' = conjugateEquiv adj adj' (𝟙 F) := by
  ext Y
  simp [conjugateEquiv_apply_app]

/-- `β` is an isomorphism, as the conjugate of the isomorphism `𝟙 F` (Lemma 7.11 (1), Mathlib's
`conjugateEquiv_iso`). -/
instance (adj adj' : F ⊣ G) : IsIso (unitsComparison adj adj') := by
  rw [unitsComparison_eq_conjugateEquiv]; infer_instance

/-- The comparison `β` of Lemma C.1 (2) as an automorphism of `G`.  It is Mathlib's
`Adjunction.rightAdjointUniq adj adj'`. -/
noncomputable def unitsComparisonIso (adj adj' : F ⊣ G) : G ≅ G :=
  asIso (unitsComparison adj adj')

/-- The morphism underlying the automorphism `unitsComparisonIso adj adj'` of `G` is the comparison
`unitsComparison adj adj'`. -/
@[simp]
theorem unitsComparisonIso_hom (adj adj' : F ⊣ G) :
    (unitsComparisonIso adj adj').hom = unitsComparison adj adj' := rfl

/-- `γ : G ⟶ G` and `𝟙 F` are mates, for the square with horizontal sides the identities, if and
only if `γ = β`. -/
theorem mate_id_eq_iff (adj adj' : F ⊣ G) (γ : G ⟶ G) :
    mate adj adj' (F.leftUnitor.hom ≫ F.rightUnitor.inv) =
      G.rightUnitor.hom ≫ γ ≫ G.leftUnitor.inv ↔ γ = unitsComparison adj adj' := by
  have h : unitsComparison adj adj' = G.rightUnitor.inv ≫
      mate adj adj' (F.leftUnitor.hom ≫ F.rightUnitor.inv) ≫ G.leftUnitor.hom := by
    ext; simp [mate]
  rw [h, eq_comm, ← Iso.eq_inv_comp, Iso.comp_inv_eq, Category.assoc]

/-- Lemma C.1 (2), the unit formula: for `γ : G ≅ G`, `η' = (γF) ∘ η` iff `γ = β`.  This is
(1) ⇔ (3) of Lemma 7.4 (`mate_eq_iff_unitSquare`) for `𝟙 F` and `γ`. -/
theorem unit_eq_iff (adj adj' : F ⊣ G) (γ : G ≅ G) :
    adj'.unit = adj.unit ≫ whiskerLeft F γ.hom ↔ γ.hom = unitsComparison adj adj' := by
  rw [← mate_id_eq_iff, mate_eq_iff_unitSquare, unitSquare_iff_app,
    NatTrans.ext_iff, funext_iff]
  refine forall_congr' fun X ↦ ?_
  simp

/-- Lemma C.1 (2), the counit formula: for `γ : G ≅ G`, `ε' = ε ∘ (Fγ⁻¹)` iff `γ = β`.  This is
(1) ⇔ (2) of Lemma 7.4 (`mate_eq_iff_counitSquare`) for `𝟙 F` and `γ`. -/
theorem counit_eq_iff (adj adj' : F ⊣ G) (γ : G ≅ G) :
    adj'.counit = whiskerRight γ.inv F ≫ adj.counit ↔ γ.hom = unitsComparison adj adj' := by
  have key : adj'.counit = whiskerRight γ.inv F ≫ adj.counit ↔
      adj.counit = whiskerRight γ.hom F ≫ adj'.counit :=
    (Iso.eq_inv_comp (isoWhiskerRight γ F)).trans eq_comm
  rw [key, ← mate_id_eq_iff, mate_eq_iff_counitSquare, counitSquare_iff_app,
    NatTrans.ext_iff, funext_iff]
  refine forall_congr' fun Y ↦ ?_
  simp

/-- `twist adj (unitsComparisonIso adj adj') = adj'`. -/
theorem twist_unitsComparisonIso (adj adj' : F ⊣ G) :
    twist adj (unitsComparisonIso adj adj') = adj' := by
  apply Adjunction.ext
  rw [twist_unit, eq_comm, unit_eq_iff, unitsComparisonIso_hom]

/-! ### Remark C.2, the torsor remark after Lemma C.1 (the `Aut(G)` half) -/

/-- Twisting by the identity does nothing. -/
theorem twist_refl (adj : F ⊣ G) : twist adj (Iso.refl G) = adj := by
  apply Adjunction.ext
  ext X; simp

/-- Twisting is an action of `Aut(G)`: twisting by `γ` and then by `δ` is twisting by the
composite `γ ≫ δ`. -/
theorem twist_trans (adj : F ⊣ G) (γ δ : G ≅ G) :
    twist (twist adj γ) δ = twist adj (γ ≪≫ δ) := by
  apply Adjunction.ext
  ext X; simp

/-- **Remark C.2** (the remark after Lemma C.1), `Aut(G)` half, for functors: the adjunction
structures on `F ⊣ G` form a torsor under `Aut(G)`; given `adj` and `adj'`, exactly one
`γ : G ≅ G` twists `adj` into `adj'`. -/
@[paper GL26 "C.2" "for functors: torsor under Aut(G)"]
theorem existsUnique_twist_eq (adj adj' : F ⊣ G) :
    ∃! γ : G ≅ G, twist adj γ = adj' := by
  refine ⟨unitsComparisonIso adj adj', twist_unitsComparisonIso adj adj', ?_⟩
  intro γ hγ
  ext1
  rw [unitsComparisonIso_hom, ← unit_eq_iff, ← hγ, twist_unit]

/-! ### The remark after Lemma C.1: the action of `Aut(F)` -/

/-- **Remark C.2** (the remark after Lemma C.1), the action of `Aut(F)`: if `F ⊣ G` with unit
`η` and counit `ε`, and `α : F ≅ F`, then `F ⊣ G` with unit `(Gα⁻¹) ∘ η` and counit `ε ∘ (αG)`.
In Mathlib's diagrammatic notation the unit is `η ≫ whiskerRight α.inv G` and the counit is
`whiskerLeft G α.hom ≫ ε`. -/
@[simps]
def twistLeft (adj : F ⊣ G) (α : F ≅ F) : F ⊣ G where
  unit := adj.unit ≫ whiskerRight α.inv G
  counit := whiskerLeft G α.hom ≫ adj.counit
  left_triangle_components X := by
    have h := α.hom.naturality (adj.unit.app X)
    have h' := adj.counit.naturality (α.inv.app X)
    simp only [Functor.comp_obj, Functor.id_obj, Functor.id_map, Functor.comp_map] at h h'
    simp only [Functor.comp_obj, Functor.id_obj, NatTrans.comp_app, whiskerLeft_app,
      whiskerRight_app, Functor.map_comp, Category.assoc]
    rw [reassoc_of% (α.hom.naturality (G.map (α.inv.app X))), reassoc_of% h, h',
      adj.left_triangle_components_assoc, Iso.hom_inv_id_app]
  right_triangle_components Y := by
    simp only [Functor.comp_obj, Functor.id_obj, NatTrans.comp_app, whiskerLeft_app,
      whiskerRight_app, Functor.map_comp, Category.assoc]
    rw [← G.map_comp_assoc (α.inv.app _), Iso.inv_hom_id_app, G.map_id, Category.id_comp,
      adj.right_triangle_components]

/-- Twisting on the left is an action of `Aut(F)`: twisting by `α` and then by `α'` is twisting
by the composite `α' ≪≫ α` (`α ∘ α'` in [GL26]). -/
theorem twistLeft_trans (adj : F ⊣ G) (α α' : F ≅ F) :
    twistLeft (twistLeft adj α) α' = twistLeft adj (α' ≪≫ α) := by
  apply Adjunction.ext
  ext X; simp

/-- **Remark C.2** (the remark after Lemma C.1), `Aut(F)` half, for functors: the adjunction
structures on `F ⊣ G` form a torsor under `Aut(F)`; given `adj` and `adj'`, exactly one
`α : F ≅ F` twists `adj` into `adj'` (Mathlib's `Adjunction.leftAdjointUniq`). -/
@[paper GL26 "C.2" "for functors: torsor under Aut(F)"]
theorem existsUnique_twistLeft_eq (adj adj' : F ⊣ G) :
    ∃! α : F ≅ F, twistLeft adj α = adj' := by
  have h₀ : twistLeft adj (adj.leftAdjointUniq adj').symm = adj' := by
    apply Adjunction.ext
    ext X
    simp
  refine ⟨(adj.leftAdjointUniq adj').symm, h₀, fun α hα ↦ ?_⟩
  ext1
  rw [← Iso.inv_eq_inv]
  ext X
  apply (adj.homEquiv _ _).injective
  have := congrArg (fun a : F ⊣ G ↦ a.unit.app X) (hα.trans h₀.symm)
  simpa [Adjunction.homEquiv_unit] using this

/-- **Remark C.2** (the remark after Lemma C.1): the actions of `Aut(G)` and of `Aut(F)` on the
adjunction structures on `F ⊣ G` commute, by the naturality of `β` (the interchange law).  See
`Bicategorical.twist_twistLeft` for the statement in a 2-category. -/
theorem twist_twistLeft (adj : F ⊣ G) (β : G ≅ G) (α : F ≅ F) :
    twist (twistLeft adj α) β = twistLeft (twist adj β) α := by
  apply Adjunction.ext
  ext X
  simp

end Adjunction

/-! ### Lemma C.1 (1) in an arbitrary bicategory -/

namespace Bicategorical

open CategoryTheory.Bicategory

variable {B : Type u₁} [CategoryTheory.Bicategory.{w, v₁} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- **Lemma C.1 (1)** (`cmp:lem:units`), in an arbitrary bicategory `B` (in particular in a
strict 2-category).  If `f ⊣ g` with unit `η : 𝟙 a ⟶ f ≫ g` and counit `ε : g ≫ f ⟶ 𝟙 b`
(Mathlib writes `f ≫ g` for `G ∘ F`), and `β : g ≅ g`, then `f ⊣ g` with unit
`η ≫ f ◁ β.hom`, that is `(βF) ∘ η`, and counit `β.inv ▷ f ≫ ε`, that is `ε ∘ (Fβ⁻¹)`.

The source statement is quoted at `exists_adjunction_unit_eq_and_counit_eq`. -/
@[simps, paper GL26 "cmp:lem:units" "(1), the twisted adjunction"]
def twist (adj : CategoryTheory.Bicategory.Adjunction f g) (β : g ≅ g) :
    CategoryTheory.Bicategory.Adjunction f g where
  unit := adj.unit ≫ f ◁ β.hom
  counit := β.inv ▷ f ≫ adj.counit
  left_triangle := by
    calc leftZigzag (adj.unit ≫ f ◁ β.hom) (β.inv ▷ f ≫ adj.counit)
        = adj.unit ▷ f ⊗≫ f ◁ ((β.hom ≫ β.inv) ▷ f) ⊗≫ f ◁ adj.counit := by
          simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]; bicategory
      _ = leftZigzag adj.unit adj.counit := by
          rw [Iso.hom_inv_id, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id]; bicategory
      _ = _ := adj.left_triangle
  right_triangle := by
    calc rightZigzag (adj.unit ≫ f ◁ β.hom) (β.inv ▷ f ≫ adj.counit)
        = g ◁ adj.unit ⊗≫ (g ◁ (f ◁ β.hom) ≫ β.inv ▷ (f ≫ g)) ⊗≫ adj.counit ▷ g := by
          bicategory
      _ = g ◁ adj.unit ⊗≫ (β.inv ▷ (f ≫ g) ≫ g ◁ (f ◁ β.hom)) ⊗≫ adj.counit ▷ g := by
          rw [whisker_exchange]
      _ = (g ◁ adj.unit ≫ β.inv ▷ (f ≫ g)) ⊗≫ ((g ≫ f) ◁ β.hom ≫ adj.counit ▷ g) := by
          bicategory
      _ = (β.inv ▷ 𝟙 a ≫ g ◁ adj.unit) ⊗≫ (adj.counit ▷ g ≫ 𝟙 b ◁ β.hom) := by
          rw [whisker_exchange, whisker_exchange]
      _ = β.inv ▷ 𝟙 a ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 b ◁ β.hom := by
          bicategory
      _ = (ρ_ g).hom ≫ (β.inv ≫ β.hom) ≫ (λ_ g).inv := by
          rw [adj.right_triangle]; bicategory
      _ = (ρ_ g).hom ≫ (λ_ g).inv := by simp

/-- **Lemma C.1 (1)** (`cmp:lem:units`), in an arbitrary bicategory `B` (in particular in a strict
2-category).  If `f ⊣ g` with unit `η` and counit `ε`, and `β : g ≅ g` is an invertible
2-morphism, then there is an adjunction `f ⊣ g` with unit `η ≫ f ◁ β.hom`, that is
`(βF) ∘ η`, and counit `β.inv ▷ f ≫ ε`, that is `ε ∘ (Fβ⁻¹)`; it is `twist adj β`.

Source statement: Let $\mathcal{T}$ be a $2$-category. Let $F\dashv G$ be an adjunction in
$\mathcal{T}$ with unit $\eta$ and counit $\epsilon$. If $\beta\colon G\Rightarrow G$ is an
invertible $2$-morphism, then $F\dashv G$ is an adjunction in $\mathcal{T}$ with unit $(\beta
F)\circ\eta$ and counit $\epsilon\circ(F\beta^{-1})$. -/
@[paper GL26 "cmp:lem:units" "(1)"]
theorem exists_adjunction_unit_eq_and_counit_eq (adj : CategoryTheory.Bicategory.Adjunction f g)
    (β : g ≅ g) :
    ∃ adj' : CategoryTheory.Bicategory.Adjunction f g,
      adj'.unit = adj.unit ≫ f ◁ β.hom ∧ adj'.counit = β.inv ▷ f ≫ adj.counit :=
  ⟨twist adj β, twist_unit adj β, twist_counit adj β⟩

/-- **Remark C.2** (the remark after Lemma C.1), the action of `Aut(F)`, in an arbitrary
bicategory: if `f ⊣ g` with unit `η` and counit `ε`, and `α : f ≅ f`, then `f ⊣ g` with unit
`η ≫ α.inv ▷ g`, that is `(Gα⁻¹) ∘ η`, and counit `g ◁ α.hom ≫ ε`, that is `ε ∘ (αG)`. -/
@[simps]
def twistLeft (adj : CategoryTheory.Bicategory.Adjunction f g) (α : f ≅ f) :
    CategoryTheory.Bicategory.Adjunction f g where
  unit := adj.unit ≫ α.inv ▷ g
  counit := g ◁ α.hom ≫ adj.counit
  left_triangle := by
    calc leftZigzag (adj.unit ≫ α.inv ▷ g) (g ◁ α.hom ≫ adj.counit)
        = adj.unit ▷ f ⊗≫ (α.inv ▷ (g ≫ f) ≫ f ◁ (g ◁ α.hom)) ⊗≫ f ◁ adj.counit := by
          bicategory
      _ = adj.unit ▷ f ⊗≫ (f ◁ (g ◁ α.hom) ≫ α.inv ▷ (g ≫ f)) ⊗≫ f ◁ adj.counit := by
          rw [← whisker_exchange]
      _ = (adj.unit ▷ f ≫ (f ≫ g) ◁ α.hom) ⊗≫ (α.inv ▷ (g ≫ f) ≫ f ◁ adj.counit) := by
          bicategory
      _ = (𝟙 a ◁ α.hom ≫ adj.unit ▷ f) ⊗≫ (f ◁ adj.counit ≫ α.inv ▷ 𝟙 b) := by
          rw [← whisker_exchange, ← whisker_exchange]
      _ = 𝟙 a ◁ α.hom ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ α.inv ▷ 𝟙 b := by
          bicategory
      _ = (λ_ f).hom ≫ (α.hom ≫ α.inv) ≫ (ρ_ f).inv := by
          rw [adj.left_triangle]; bicategory
      _ = (λ_ f).hom ≫ (ρ_ f).inv := by simp
  right_triangle := by
    calc rightZigzag (adj.unit ≫ α.inv ▷ g) (g ◁ α.hom ≫ adj.counit)
        = g ◁ adj.unit ⊗≫ g ◁ ((α.inv ≫ α.hom) ▷ g) ⊗≫ adj.counit ▷ g := by
          simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]; bicategory
      _ = rightZigzag adj.unit adj.counit := by
          rw [Iso.inv_hom_id, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id]; bicategory
      _ = _ := adj.right_triangle

/-- **Remark C.2** (the remark after Lemma C.1), in an arbitrary bicategory: the actions of
`Aut(G)` (`twist`) and of `Aut(F)` (`twistLeft`) on the pairs (unit, counit) of adjunction
structures on `f ⊣ g` commute.  Both sides have unit `(βF) ∘ (Gα⁻¹) ∘ η = (Gα⁻¹) ∘ (βF) ∘ η` and
counit `ε ∘ (αG) ∘ (Fβ⁻¹) = ε ∘ (Fβ⁻¹) ∘ (αG)`, by the interchange law (`whisker_exchange`). -/
@[paper GL26 "C.2" "the actions commute, as an equation of adjunctions"]
theorem twist_twistLeft (adj : CategoryTheory.Bicategory.Adjunction f g) (β : g ≅ g)
    (α : f ≅ f) : twist (twistLeft adj α) β = twistLeft (twist adj β) α :=
  CategoryTheory.Bicategory.Adjunction.ext
    (by simp only [twist_unit, twistLeft_unit, Category.assoc, whisker_exchange])
    (by simp only [twist_counit, twistLeft_counit, ← Category.assoc, whisker_exchange])

end Bicategorical

open FourierMukai.CategoricalPreliminaries.Adjunction in
/-- **Lemma C.1** (`cmp:lem:units`), in `Cat`.  Let `adj = (η, ε)` and `adj' = (η', ε')` be two
adjunction structures on `F ⊣ G`, and `β = (Gε) ∘ (η'G)` (`unitsComparison adj adj'`).
Then `β` is invertible, and an automorphism `γ` of `G` satisfies `η' = (γF) ∘ η` iff it
satisfies `ε' = ε ∘ (Fγ⁻¹)` iff `γ = β`; `β` satisfies both.  Part (1) of the lemma is
`FourierMukai.CategoricalPreliminaries.Adjunction.twist`. -/
@[paper GL26 "cmp:lem:units" "for functors"]
theorem unitsComparisonIso_spec {F : C ⥤ C'} {G : C' ⥤ C} (adj adj' : F ⊣ G) :
    IsIso (unitsComparison adj adj') ∧
    adj'.unit = adj.unit ≫ whiskerLeft F (unitsComparisonIso adj adj').hom ∧
    adj'.counit = whiskerRight (unitsComparisonIso adj adj').inv F ≫ adj.counit ∧
    ∀ γ : G ≅ G,
      (adj'.unit = adj.unit ≫ whiskerLeft F γ.hom ↔ γ.hom = unitsComparison adj adj') ∧
      (adj'.counit = whiskerRight γ.inv F ≫ adj.counit ↔
        γ.hom = unitsComparison adj adj') :=
  ⟨inferInstance, (unit_eq_iff adj adj' _).2 rfl, (counit_eq_iff adj adj' _).2 rfl,
    fun γ ↦ ⟨unit_eq_iff adj adj' γ, counit_eq_iff adj adj' γ⟩⟩

namespace Adjunction

variable {F : C ⥤ C'} {G : C' ⥤ C}

/-- **Remark C.5** (`cmp:rem:enhanced`), the criterion for full faithfulness: for two adjunctions
`adj` and `adj'` between the same functors `F ⊣ G`, the unit of `adj` is an isomorphism if and only
if the unit of `adj'` is.  By Lemma C.1 (2), `η' = (βF) ∘ η` with `β` invertible.

Source statement: "By Lemma C.1 (2), changing the adjunction data preserves the cones of its unit
and counit up to isomorphism.  Hence, the criteria for full faithfulness and equivalence, as well
as Theorem 12.3, are independent of this choice."  The statement here is the independence of the
criteria; Theorem 12.3 is not part of it. -/
@[paper GL26 "cmp:rem:enhanced" "criteria independent, unit"]
theorem isIso_unit_iff_of_adjunction (adj adj' : F ⊣ G) : IsIso adj.unit ↔ IsIso adj'.unit := by
  rw [(unitsComparisonIso_spec adj adj').2.1, isIso_comp_right_iff]

/-- **Remark C.5** (`cmp:rem:enhanced`), the criterion for the right adjoint: for two adjunctions
`adj` and `adj'` between the same functors `F ⊣ G`, the counit of `adj` is an isomorphism if and
only if the counit of `adj'` is.  By Lemma C.1 (2), `ε' = ε ∘ (Fβ⁻¹)` with `β` invertible. -/
@[paper GL26 "cmp:rem:enhanced" "criteria independent, counit"]
theorem isIso_counit_iff_of_adjunction (adj adj' : F ⊣ G) :
    IsIso adj.counit ↔ IsIso adj'.counit := by
  rw [(unitsComparisonIso_spec adj adj').2.2.1, isIso_comp_left_iff]

end Adjunction

/-! ### Lemma-Definition 7.10 -/

/-- A functor `F : C ⥤ C'` is **representably fully faithful** (footnote to
Lemma-Definition 7.10, `def:adj_equiv`, in `𝒯 = Cat`) if postcomposition with `F`,
`(D ⥤ C) ⥤ (D ⥤ C')`, is full and faithful for every category `D : Type w` with
`Category.{w'} D`. -/
def RepresentablyFullyFaithful (F : C ⥤ C') : Prop :=
  ∀ (D : Type w) [Category.{w'} D],
    ((whiskeringRight D C C').obj F).Full ∧ ((whiskeringRight D C C').obj F).Faithful

/-- The underlying type of a category with one object and one morphism. -/
structure PointCat : Type w where
  /-- The unique object. -/
  mk ::

/-- The category with one object and one morphism, with morphisms in `Type w'`. -/
instance PointCat.instCategory : Category.{w'} PointCat.{w} where
  Hom _ _ := PUnit.{w' + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- If postcomposition with `F` is full and faithful on functors out of a category `D` with an
object, then `F` is full and faithful (evaluate at constant functors). -/
private theorem full_faithful_of_whiskeringRight (F : C ⥤ C') {D : Type u₃} [Category.{v₃} D]
    (d : D)
    [((whiskeringRight D C C').obj F).Full] [((whiskeringRight D C C').obj F).Faithful] :
    F.Full ∧ F.Faithful := by
  refine ⟨⟨fun {X Y} f ↦ ?_⟩, ⟨fun {X Y} f g hfg ↦ ?_⟩⟩
  · obtain ⟨a, ha⟩ := ((whiskeringRight D C C').obj F).map_surjective
      (X := (Functor.const D).obj X) (Y := (Functor.const D).obj Y)
      ((Functor.constComp D X F).hom ≫ (Functor.const D).map f ≫ (Functor.constComp D Y F).inv)
    refine ⟨a.app d, ?_⟩
    simpa using congr_arg (fun t ↦ t.app d) ha
  · have := ((whiskeringRight D C C').obj F).map_injective
      (X := (Functor.const D).obj X) (Y := (Functor.const D).obj Y)
      (a₁ := (Functor.const D).map f) (a₂ := (Functor.const D).map g) (by ext; simpa using hfg)
    exact congr_arg (fun t ↦ t.app d) this

/-- The footnote to Lemma-Definition 7.10 (`def:adj_equiv`): in `Cat`, representable full
faithfulness is ordinary full faithfulness (for every choice of universes). -/
theorem representablyFullyFaithful_iff (F : C ⥤ C') :
    RepresentablyFullyFaithful.{w, w'} F ↔ F.Full ∧ F.Faithful := by
  constructor
  · intro h
    obtain ⟨_, _⟩ := h PointCat.{w}
    exact full_faithful_of_whiskeringRight F (D := PointCat.{w}) PointCat.mk
  · rintro ⟨_, _⟩ D _
    let hF : F.FullyFaithful := .ofFullyFaithful F
    exact ⟨(hF.whiskeringRight D).full, (hF.whiskeringRight D).faithful⟩

variable {F : C ⥤ C'} {G : C' ⥤ C}

/-- Step of the proof of Lemma-Definition 7.10 (`def:adj_equiv`): a left adjoint is
representably fully faithful iff the unit is an isomorphism. -/
theorem representablyFullyFaithful_left_iff_isIso_unit (adj : F ⊣ G) :
    RepresentablyFullyFaithful.{w, w'} F ↔ IsIso adj.unit := by
  rw [representablyFullyFaithful_iff]
  constructor
  · rintro ⟨_, _⟩; infer_instance
  · intro _
    exact ⟨adj.fullyFaithfulLOfIsIsoUnit.full, adj.fullyFaithfulLOfIsIsoUnit.faithful⟩

/-- Step of the proof of Lemma-Definition 7.10 (`def:adj_equiv`): a right adjoint is
representably fully faithful iff the counit is an isomorphism. -/
theorem representablyFullyFaithful_right_iff_isIso_counit (adj : F ⊣ G) :
    RepresentablyFullyFaithful.{w, w'} G ↔ IsIso adj.counit := by
  rw [representablyFullyFaithful_iff]
  constructor
  · rintro ⟨_, _⟩; infer_instance
  · intro _
    exact ⟨adj.fullyFaithfulROfIsIsoCounit.full, adj.fullyFaithfulROfIsIsoCounit.faithful⟩

/-- **Lemma-Definition 7.10** (`def:adj_equiv`), in `Cat`.  For an adjunction `F ⊣ G` with unit
`η` and counit `ε`, the following are equivalent:
(1) `F` is an equivalence; (2) `G` is an equivalence; (3) `F` and `G` are representably
fully faithful; (4) `η` and `ε` are isomorphisms. -/
@[paper GL26 "def:adj_equiv" "for functors"]
theorem adjunction_isEquivalence_tfae (adj : F ⊣ G) :
    List.TFAE [F.IsEquivalence, G.IsEquivalence,
      RepresentablyFullyFaithful.{w, w'} F ∧ RepresentablyFullyFaithful.{w, w'} G,
      IsIso adj.unit ∧ IsIso adj.counit] := by
  tfae_have 1 → 4 := fun _ ↦ ⟨inferInstance, inferInstance⟩
  tfae_have 2 → 4 := fun _ ↦ ⟨inferInstance, inferInstance⟩
  tfae_have 4 → 1 := fun ⟨_, _⟩ ↦ adj.toEquivalence.isEquivalence_functor
  tfae_have 4 → 2 := fun ⟨_, _⟩ ↦ adj.toEquivalence.isEquivalence_inverse
  tfae_have 3 ↔ 4 := by
    rw [representablyFullyFaithful_left_iff_isIso_unit adj,
      representablyFullyFaithful_right_iff_isIso_counit adj]
  tfae_finish

end FourierMukai.CategoricalPreliminaries
