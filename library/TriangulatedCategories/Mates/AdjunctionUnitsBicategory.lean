/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import TriangulatedCategories.Defs
public import TriangulatedCategories.Mates.AdjunctionUnits
public import TriangulatedCategories.Mates.Bicategory
public import TriangulatedCategories.TwoCategory.Triangulated
import TriangulatedCategories.Basic

/-!
# Lemma C.1 in an arbitrary 2-category, and in `Triang`

This file formalizes, from

  E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*
  (GL26), Appendix C:

* **Lemma C.1** (`cmp:lem:units`) in an arbitrary bicategory `𝒯`
(`Bicategorical.unitsComparisonIso_spec`):
  part (1) is `Bicategorical.twist`
  (`library/TriangulatedCategories/Mates/AdjunctionUnits.lean`); for part (2),
  `Bicategorical.unitsComparison adj adj'` is `β = (Gε) ∘ (η'G)`, it is the conjugate of
  `𝟙 F` (`unitsComparison_eq_conjugateEquiv`, Mathlib's bicategorical `conjugateEquiv`), hence
  invertible by Lemma 7.11 (1), and an automorphism `γ` of `G` satisfies `η' = (γF) ∘ η` iff it
  satisfies
  `ε' = ε ∘ (Fγ⁻¹)` iff `γ = β` (`unit_eq_iff`, `counit_eq_iff`).
* "In particular this holds in `𝒯 = Triang`": `Triang.twist_and_unitsComparisonIso_spec` is the
instance
  `𝒯 = Triang` (Definition B.8,
  `library/TriangulatedCategories/TwoCategory/Triangulated.lean`).  In terms of functors:
  - `Adjunction.instCommShiftTwist`: if `F ⊣ G` is a triadjunction (unit and counit commute with
    the shifts, Mathlib's `Adjunction.CommShift`; Definition B.9) and `β : G ≅ G` is
    trinatural, the twisted adjunction of part (1) is a triadjunction;
  - `Adjunction.instCommShiftUnitsComparison`: the comparison `β` of two triadjunction structures
    on `F ⊣ G` is trinatural, so it is a 2-isomorphism of `Triang`, and it is the unique one
    satisfying the formulas of part (2) (`Triang.twist_and_unitsComparisonIso_spec`; uniqueness
    among all
    automorphisms of `G` in `Cat` is
    `DCAG.CategoricalPreliminaries.unitsComparisonIso_spec`).

* **Remark C.2**, the remark after Lemma C.1, in an arbitrary bicategory: the adjunction
  structures on `f ⊣ g` are a torsor under `Aut(G)` (`instMulActionAutAdjunction`,
  `existsUnique_aut_smul_eq`, `exists_mulAction_aut_existsUnique_smul_eq`) and under `Aut(F)`,
  whose action composes as a right action (`instMulActionAutOpAdjunction`,
  `existsUnique_autOp_smul_eq`, `exists_mulAction_autOp_existsUnique_smul_eq`), and the two
  actions commute (`exists_mulAction_aut_autOp_smulCommClass`); the anti-isomorphism by
  conjugates is `Bicategorical.exists_mulEquiv_aut_conjugateEquiv`
  (`Mates/AdjointEquivalenceBicategory.lean`).
* **Remark C.5** (`cmp:rem:enhanced`), the consequence of Lemma C.1 (2) it states: the cones of
  the unit and of the counit do not depend on the adjunction data
  (`Adjunction.nonempty_iso_triangle_unit_and_counit`).

## Implementation notes
* Bicategories are Mathlib's (weak) bicategories; strict 2-categories are a special
  case, and the coherence isomorphisms are handled by the `bicategory` tactic.
* Mathlib writes `f ≫ g` for `G ∘ F`: the unit is `η : 𝟙 a ⟶ f ≫ g`, the counit
  `ε : g ≫ f ⟶ 𝟙 b`, `(βF) ∘ η` is `η ≫ f ◁ β`, `ε ∘ (Fβ⁻¹)` is `β⁻¹ ▷ f ≫ ε`, and
  `β = (Gε) ∘ (η'G)` is `(ρ_ g).inv ≫ g ◁ η' ≫ (α_ g f g).inv ≫ ε ▷ g ≫ (λ_ g).hom`.

## References

* [GL26, Lemma C.1, Remarks C.2 and C.5]
-/

@[expose] public section

namespace DCAG.CategoricalPreliminaries

open CategoryTheory CategoryTheory.Functor

universe w v u

/-! ### Lemma C.1 (2) in an arbitrary bicategory -/

namespace Bicategorical

open CategoryTheory.Bicategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g g' : b ⟶ a}

/-- `unitsComparison adj adj'` is the conjugate of `𝟙 f` with respect to `adj` and `adj'`
(Lemma C.1 (2)). -/
theorem unitsComparison_eq_conjugateEquiv (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f g') :
    unitsComparison adj adj' = conjugateEquiv adj adj' (𝟙 f) := by
  simp [conjugateEquiv_apply', unitsComparison_eq]

instance (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f g') :
    IsIso (unitsComparison adj adj') := by
  rw [unitsComparison_eq_conjugateEquiv]; infer_instance

/-- The comparison `β` of Lemma C.1 (2) as an isomorphism `g ≅ g'`. -/
noncomputable def unitsComparisonIso (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f g') : g ≅ g' :=
  asIso (unitsComparison adj adj')

/-- The 2-morphism underlying the isomorphism `unitsComparisonIso adj adj'` between two right
adjoints of `f` is the comparison `unitsComparison adj adj'`. -/
@[simp]
theorem unitsComparisonIso_hom (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f g') :
    (unitsComparisonIso adj adj').hom = unitsComparison adj adj' := rfl

/-- `γ : g ⟶ g'` and `𝟙 f` are mates, for the square with horizontal sides the identities, if and
only if `γ = β`: the mate of `𝟙 f` is its conjugate. -/
theorem mateEquiv_id_eq_iff (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f g') (γ : g ⟶ g') :
    mateEquiv adj adj' ((λ_ f).hom ≫ (ρ_ f).inv) = (ρ_ g).hom ≫ γ ≫ (λ_ g').inv ↔
      γ = unitsComparison adj adj' := by
  rw [unitsComparison_eq_conjugateEquiv, conjugateEquiv_apply, Category.id_comp, eq_comm,
    ← Iso.eq_inv_comp, Iso.comp_inv_eq, Category.assoc]

/-- Lemma C.1 (2), the unit formula: a 2-morphism `γ : g ⟶ g'` satisfies `η' = (γF) ∘ η` if and
only if `γ = β`.  This is (1) ⇔ (3) of Lemma 7.4 (`mateEquiv_eq_iff_unitSquare`) for `𝟙 f` and
`γ`. -/
theorem unit_eq_comp_whiskerLeft_iff (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f g') (γ : g ⟶ g') :
    adj'.unit = adj.unit ≫ f ◁ γ ↔ γ = unitsComparison adj adj' := by
  rw [← mateEquiv_id_eq_iff, mateEquiv_eq_iff_unitSquare, unitSquare_iff,
    ← cancel_mono (f ◁ (λ_ g').inv)]
  refine Eq.congr ?_ ?_ <;> bicategory

/-- Lemma C.1 (2), the counit formula: a 2-morphism `γ : g ⟶ g'` satisfies `ε = ε' ∘ (Fγ)` if and
only if `γ = β`.  This is (1) ⇔ (2) of Lemma 7.4 (`mateEquiv_eq_iff_counitSquare`) for `𝟙 f` and
`γ`. -/
theorem whiskerRight_comp_counit_eq_iff (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f g') (γ : g ⟶ g') :
    γ ▷ f ≫ adj'.counit = adj.counit ↔ γ = unitsComparison adj adj' := by
  rw [← mateEquiv_id_eq_iff, mateEquiv_eq_iff_counitSquare, counitSquare_iff,
    ← cancel_epi ((ρ_ g).hom ▷ f)]
  refine Eq.congr ?_ ?_ <;> bicategory

/-- The unit formula of Lemma C.1 (2) for `β`: `η' = (βF) ∘ η`. -/
theorem unit_comp_whiskerLeft_unitsComparison (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f g') :
    adj.unit ≫ f ◁ unitsComparison adj adj' = adj'.unit :=
  ((unit_eq_comp_whiskerLeft_iff adj adj' _).2 rfl).symm

/-- The counit formula of Lemma C.1 (2) for `β`, in the form `ε = ε' ∘ (Fβ)`. -/
theorem unitsComparison_whiskerRight_comp_counit
    (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f g') :
    unitsComparison adj adj' ▷ f ≫ adj'.counit = adj.counit :=
  (whiskerRight_comp_counit_eq_iff adj adj' _).2 rfl

/-- Lemma C.1 (2), the unit formula, in a bicategory: for `γ : g ≅ g`, `η' = (γF) ∘ η` iff
`γ = β`. -/
theorem unit_eq_iff (adj adj' : CategoryTheory.Bicategory.Adjunction f g) (γ : g ≅ g) :
    adj'.unit = adj.unit ≫ f ◁ γ.hom ↔ γ.hom = unitsComparison adj adj' :=
  unit_eq_comp_whiskerLeft_iff adj adj' γ.hom

/-- Lemma C.1 (2), the counit formula, in a bicategory: for `γ : g ≅ g`, `ε' = ε ∘ (Fγ⁻¹)`
iff `γ = β`. -/
theorem counit_eq_iff (adj adj' : CategoryTheory.Bicategory.Adjunction f g) (γ : g ≅ g) :
    adj'.counit = γ.inv ▷ f ≫ adj.counit ↔ γ.hom = unitsComparison adj adj' := by
  rw [← whiskerRight_comp_counit_eq_iff]
  exact (Iso.eq_inv_comp (whiskerRightIso γ f))

/-- **Lemma C.1** (`cmp:lem:units`), part (2), in an arbitrary bicategory `𝒯`.  Let
`adj = (η, ε)` and `adj' = (η', ε')` be two adjunction structures on `f ⊣ g`, and
`β = (Gε) ∘ (η'G)` (`unitsComparison adj adj'`).  Then `β` is invertible (Lemma 7.11 (1), for the
conjugate `β` of `𝟙 f`), and an automorphism
`γ` of `g` satisfies `η' = (γF) ∘ η` iff it satisfies `ε' = ε ∘ (Fγ⁻¹)` iff `γ = β`; `β`
satisfies both.  Part (1) is `Bicategorical.twist`.

The source statement is quoted at `exists_iso_hom_eq_unitsComparison`. -/
@[paper GL26 "cmp:lem:units" "(2), with unitsComparisonIso"]
theorem unitsComparisonIso_spec (adj adj' : CategoryTheory.Bicategory.Adjunction f g) :
    IsIso (unitsComparison adj adj') ∧
    adj'.unit = adj.unit ≫ f ◁ (unitsComparisonIso adj adj').hom ∧
    adj'.counit = (unitsComparisonIso adj adj').inv ▷ f ≫ adj.counit ∧
    ∀ γ : g ≅ g,
      (adj'.unit = adj.unit ≫ f ◁ γ.hom ↔ γ.hom = unitsComparison adj adj') ∧
      (adj'.counit = γ.inv ▷ f ≫ adj.counit ↔ γ.hom = unitsComparison adj adj') :=
  ⟨inferInstance, (unit_eq_iff adj adj' _).2 rfl, (counit_eq_iff adj adj' _).2 rfl,
    fun γ ↦ ⟨unit_eq_iff adj adj' γ, counit_eq_iff adj adj' γ⟩⟩

/-- **Lemma C.1** (`cmp:lem:units`), part (2), in an arbitrary bicategory `𝒯`.  Let
`adj = (η, ε)` and `adj' = (η', ε')` be two adjunction structures on `f ⊣ g`, and
`β = (Gε) ∘ (η'G)` (`unitsComparison adj adj'`).  Then `β` is invertible (Lemma 7.11 (1), for the
conjugate `β` of `𝟙 f`): it is the forward morphism of an automorphism of `g` that satisfies
`η' = (βF) ∘ η` and `ε' = ε ∘ (Fβ⁻¹)`; and an
automorphism `γ` of `g` satisfies either formula only if `γ = β`.

Source statement: Let $\mathcal{T}$ be a $2$-category. Let $F\dashv G$ be an adjunction in
$\mathcal{T}$ with unit $\eta$ and counit $\epsilon$. [...] If $F\dashv G$ also has unit
$\eta^\prime$ and counit $\epsilon^\prime$, then $\beta=(G\epsilon)\circ(\eta^\prime G)$ is the
unique invertible $2$-morphism $G\Rightarrow G$ satisfying any of the following equivalent two
formulas: $\eta^\prime=(\beta F)\circ\eta$, $\epsilon^\prime=\epsilon\circ(F\beta^{-1})$. -/
@[paper GL26 "cmp:lem:units" "(2)"]
theorem exists_iso_hom_eq_unitsComparison (adj adj' : CategoryTheory.Bicategory.Adjunction f g) :
    (∃ β : g ≅ g, β.hom = unitsComparison adj adj' ∧
      adj'.unit = adj.unit ≫ f ◁ β.hom ∧ adj'.counit = β.inv ▷ f ≫ adj.counit) ∧
    ∀ γ : g ≅ g,
      (adj'.unit = adj.unit ≫ f ◁ γ.hom ↔ γ.hom = unitsComparison adj adj') ∧
      (adj'.counit = γ.inv ▷ f ≫ adj.counit ↔ γ.hom = unitsComparison adj adj') :=
  ⟨⟨unitsComparisonIso adj adj', rfl, (unit_eq_iff adj adj' _).2 rfl,
      (counit_eq_iff adj adj' _).2 rfl⟩,
    fun γ ↦ ⟨unit_eq_iff adj adj' γ, counit_eq_iff adj adj' γ⟩⟩

/-! ### Remark C.2: the adjunction structures on `f ⊣ g` are a torsor -/

/-- Twisting by the identity of `g` does nothing. -/
@[simp]
theorem twist_refl (adj : CategoryTheory.Bicategory.Adjunction f g) :
    twist adj (Iso.refl g) = adj :=
  CategoryTheory.Bicategory.Adjunction.ext (by simp) (by simp)

/-- Twisting by `β` and then by `γ` is twisting by the composite `β ≪≫ γ`. -/
theorem twist_twist (adj : CategoryTheory.Bicategory.Adjunction f g) (β γ : g ≅ g) :
    twist (twist adj β) γ = twist adj (β ≪≫ γ) :=
  CategoryTheory.Bicategory.Adjunction.ext (by simp) (by simp)

/-- Twisting on the left by the identity of `f` does nothing. -/
@[simp]
theorem twistLeft_refl (adj : CategoryTheory.Bicategory.Adjunction f g) :
    twistLeft adj (Iso.refl f) = adj :=
  CategoryTheory.Bicategory.Adjunction.ext (by simp) (by simp)

/-- Twisting on the left by `α` and then by `α'` is twisting by the composite `α' ≪≫ α`
(`α ∘ α'` in [GL26]): the formula of the action of `Aut(F)` composes as a right action. -/
theorem twistLeft_twistLeft (adj : CategoryTheory.Bicategory.Adjunction f g) (α α' : f ≅ f) :
    twistLeft (twistLeft adj α) α' = twistLeft adj (α' ≪≫ α) :=
  CategoryTheory.Bicategory.Adjunction.ext (by simp) (by simp)

/-- The action of `Aut(G)` on the adjunction structures on `f ⊣ g` (Remark C.2):
`β • (η, ε) = ((βF) ∘ η, ε ∘ (Fβ⁻¹))`, the adjunction `twist adj β`. -/
instance instMulActionAutAdjunction :
    MulAction (Aut g) (CategoryTheory.Bicategory.Adjunction f g) where
  smul β adj := twist adj β.asIso
  one_smul := twist_refl
  mul_smul β γ adj := (twist_twist adj γ.asIso β.asIso).symm

/-- The action of an automorphism `β` of `g` on the adjunctions `f ⊣ g` is the twist by `β`. -/
theorem aut_smul_eq_twist (β : Aut g) (adj : CategoryTheory.Bicategory.Adjunction f g) :
    β • adj = twist adj β.asIso :=
  rfl

/-- The action of `Aut(F)` on the adjunction structures on `f ⊣ g` (Remark C.2):
`α • (η, ε) = ((Gα⁻¹) ∘ η, ε ∘ (αG))`, the adjunction `twistLeft adj α`.  The formula composes as
a right action of `Aut(F)` (`twistLeft_twistLeft`), that is, as an action of `Aut(F)ᵐᵒᵖ`. -/
instance instMulActionAutOpAdjunction :
    MulAction (Aut f)ᵐᵒᵖ (CategoryTheory.Bicategory.Adjunction f g) where
  smul α adj := twistLeft adj α.unop.asIso
  one_smul := twistLeft_refl
  mul_smul α α' adj := (twistLeft_twistLeft adj α'.unop.asIso α.unop.asIso).symm

/-- The action of an automorphism `α` of `f`, as an element of the opposite group, on the
adjunctions `f ⊣ g` is the twist by `α` on the left adjoint. -/
theorem autOp_smul_eq_twistLeft (α : (Aut f)ᵐᵒᵖ)
    (adj : CategoryTheory.Bicategory.Adjunction f g) :
    α • adj = twistLeft adj α.unop.asIso :=
  rfl

/-- The actions of `Aut(G)` and of `Aut(F)` on the adjunction structures on `f ⊣ g` commute
(`twist_twistLeft`, by the interchange law). -/
instance : SMulCommClass (Aut g) (Aut f)ᵐᵒᵖ (CategoryTheory.Bicategory.Adjunction f g) where
  smul_comm β α adj := twist_twistLeft adj β.asIso α.unop.asIso

/-- `Aut(G)` acts simply transitively on the adjunction structures on `f ⊣ g`: exactly one
automorphism of `g` carries `adj` to `adj'`, the comparison `β = (Gε) ∘ (η'G)` of Lemma C.1 (2). -/
theorem existsUnique_aut_smul_eq (adj adj' : CategoryTheory.Bicategory.Adjunction f g) :
    ∃! β : Aut g, β • adj = adj' := by
  refine ⟨.of (unitsComparisonIso adj adj'), ?_, fun β hβ ↦ ?_⟩
  · exact (aut_smul_eq_twist _ adj).trans <| CategoryTheory.Bicategory.Adjunction.ext
      ((twist_unit adj _).trans ((unit_eq_iff adj adj' _).2 rfl).symm)
      ((twist_counit adj _).trans ((counit_eq_iff adj adj' _).2 rfl).symm)
  · ext : 1
    apply Iso.ext
    rw [unitsComparisonIso_hom, ← unit_eq_iff, ← hβ, aut_smul_eq_twist, twist_unit]

/-- The unit of `l₁ ⊣ r₁` followed by the conjugate of `α : l₂ ⟶ l₁` is the unit of `l₂ ⊣ r₂`
followed by `α`: `η₁ ≫ l₁ ◁ conj(α) = η₂ ≫ α ▷ r₂`. -/
theorem unit_comp_whiskerLeft_conjugateEquiv {c d : B} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}
    (adj₁ : CategoryTheory.Bicategory.Adjunction l₁ r₁)
    (adj₂ : CategoryTheory.Bicategory.Adjunction l₂ r₂) (α : l₂ ⟶ l₁) :
    adj₁.unit ≫ l₁ ◁ conjugateEquiv adj₁ adj₂ α = adj₂.unit ≫ α ▷ r₂ :=
  calc adj₁.unit ≫ l₁ ◁ conjugateEquiv adj₁ adj₂ α
      = 𝟙 _ ⊗≫ (adj₁.unit ▷ 𝟙 c ≫ (l₁ ≫ r₁) ◁ (adj₂.unit ≫ α ▷ r₂)) ⊗≫
          l₁ ◁ adj₁.counit ▷ r₂ ⊗≫ 𝟙 _ := by
        rw [conjugateEquiv_apply']; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 c ◁ (adj₂.unit ≫ α ▷ r₂) ≫ adj₁.unit ▷ (l₁ ≫ r₂)) ⊗≫
          l₁ ◁ adj₁.counit ▷ r₂ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = (adj₂.unit ≫ α ▷ r₂) ⊗≫ leftZigzag adj₁.unit adj₁.counit ▷ r₂ ⊗≫ 𝟙 _ := by
        bicategory
    _ = adj₂.unit ≫ α ▷ r₂ := by
        rw [adj₁.left_triangle]; bicategory

/-- Twisting on the left by `α` is twisting by the conjugate of `α⁻¹`. -/
private theorem twistLeft_eq_twist (adj : CategoryTheory.Bicategory.Adjunction f g) (α : f ≅ f) :
    twistLeft adj α = twist adj (conjugateIsoEquiv adj adj α.symm) := by
  set β := conjugateIsoEquiv adj adj α.symm
  have hunit : (twistLeft adj α).unit = adj.unit ≫ f ◁ β.hom := by
    rw [twistLeft_unit, Bicategory.conjugateIsoEquiv_apply_hom, Iso.symm_hom,
      unit_comp_whiskerLeft_conjugateEquiv]
  have hβ := (unit_eq_iff adj (twistLeft adj α) β).1 hunit
  exact CategoryTheory.Bicategory.Adjunction.ext (hunit.trans (twist_unit adj β).symm)
    (((counit_eq_iff adj _ β).2 hβ).trans (twist_counit adj β).symm)

/-- `Aut(F)` acts simply transitively on the adjunction structures on `f ⊣ g` (through
`Aut(F)ᵐᵒᵖ`): exactly one automorphism of `f` carries `adj` to `adj'`. -/
theorem existsUnique_autOp_smul_eq (adj adj' : CategoryTheory.Bicategory.Adjunction f g) :
    ∃! α : (Aut f)ᵐᵒᵖ, α • adj = adj' := by
  have key (α : (Aut f)ᵐᵒᵖ) :
      α • adj = (Aut.of (conjugateIsoEquiv adj adj α.unop.asIso.symm)) • adj := by
    rw [autOp_smul_eq_twistLeft, twistLeft_eq_twist, aut_smul_eq_twist]
  obtain ⟨β, hβ, huniq⟩ := existsUnique_aut_smul_eq adj adj'
  refine ⟨.op (.of ((conjugateIsoEquiv adj adj).symm β.asIso).symm), ?_, fun α hα ↦ ?_⟩
  · change _ • adj = adj'
    rw [key]
    simpa using hβ
  · have h := huniq _ ((key α).symm.trans hα)
    apply MulOpposite.unop_injective
    ext : 1
    simp [← h]

/-- **Remark C.2**, first claim (the remark after Lemma C.1, `cmp:lem:units`), in an arbitrary
bicategory: the adjunction structures `(η, ε)` on `f ⊣ g` form a torsor under `Aut(G)`, with
action `β · (η, ε) = ((βF) ∘ η, ε ∘ (Fβ⁻¹))`.  (Mathlib writes `η ≫ f ◁ β` for `(βF) ∘ η` and
`β⁻¹ ▷ f ≫ ε` for `ε ∘ (Fβ⁻¹)`.)

Source statement: Let $F\colon \mathcal{C}\leftrightarrows \mathcal{D}\colon G$ be opposing
$1$-morphisms in a $2$-category $\mathcal{T}$. \Cref{cmp:lem:units} says that the collection of
pairs of $2$-morphisms $\{(\eta\colon \operatorname{id}_\mathcal{C}\Rightarrow
GF,\epsilon\colon FG\Rightarrow \operatorname{id}_\mathcal{D}) : (F,G,\eta,\epsilon)\textrm{ is
an adjunction in } \mathcal{T}\}$ is a torsor over $\operatorname{Aut}_\mathcal{T}(G)$, the family
of $2$-automorphisms of $G$, with action given by $\beta\cdot(\eta,\epsilon)=(\beta
F\circ\eta,\epsilon\circ(F\beta^{-1}))$, $\beta\in\operatorname{Aut}_\mathcal{T}(G)$. -/
@[paper GL26 "C.2" "(torsor under Aut(G))"]
theorem exists_mulAction_aut_existsUnique_smul_eq :
    ∃ _ : MulAction (Aut g) (CategoryTheory.Bicategory.Adjunction f g),
      (∀ (β : Aut g) (adj : CategoryTheory.Bicategory.Adjunction f g),
        (β • adj).unit = adj.unit ≫ f ◁ β.asIso.hom ∧
          (β • adj).counit = β.asIso.inv ▷ f ≫ adj.counit) ∧
      ∀ adj adj' : CategoryTheory.Bicategory.Adjunction f g, ∃! β : Aut g, β • adj = adj' :=
  ⟨instMulActionAutAdjunction, fun _ _ ↦ ⟨twist_unit _ _, twist_counit _ _⟩,
    existsUnique_aut_smul_eq⟩

/-- **Remark C.2**, second claim, in an arbitrary bicategory: the adjunction structures on
`f ⊣ g` also form a torsor under `Aut(F)`, with `α · (η, ε) = ((Gα⁻¹) ∘ η, ε ∘ (αG))`.  This
formula composes as a right action (`α' · (α · (η, ε)) = (α ∘ α') · (η, ε)`), so the torsor is
one under `Aut(F)ᵐᵒᵖ`; Mathlib writes `η ≫ α⁻¹ ▷ g` for `(Gα⁻¹) ∘ η` and `g ◁ α ≫ ε` for
`ε ∘ (αG)`.

Source statement: Let $F\colon \mathcal{C}\leftrightarrows \mathcal{D}\colon G$ be opposing
$1$-morphisms in a $2$-category $\mathcal{T}$. [...] By duality, \eqref{eq:torsor_adj} is also a
torsor over $\operatorname{Aut}_\mathcal{T}(F)^{\operatorname{op}}$, with action given by
$\alpha\cdot(\eta,\epsilon)=((G\alpha^{-1})\circ\eta,\epsilon\circ\alpha G)$,
$\alpha\in\operatorname{Aut}_\mathcal{T}(F)$. -/
@[paper GL26 "C.2" "(torsor under Aut(F))"]
theorem exists_mulAction_autOp_existsUnique_smul_eq :
    ∃ _ : MulAction (Aut f)ᵐᵒᵖ (CategoryTheory.Bicategory.Adjunction f g),
      (∀ (α : (Aut f)ᵐᵒᵖ) (adj : CategoryTheory.Bicategory.Adjunction f g),
        (α • adj).unit = adj.unit ≫ α.unop.asIso.inv ▷ g ∧
          (α • adj).counit = g ◁ α.unop.asIso.hom ≫ adj.counit) ∧
      ∀ adj adj' : CategoryTheory.Bicategory.Adjunction f g,
        ∃! α : (Aut f)ᵐᵒᵖ, α • adj = adj' :=
  ⟨instMulActionAutOpAdjunction, fun _ _ ↦ ⟨twistLeft_unit _ _, twistLeft_counit _ _⟩,
    existsUnique_autOp_smul_eq⟩

/-- **Remark C.2**, third claim, in an arbitrary bicategory: the actions of `Aut(G)` and of
`Aut(F)` on the adjunction structures on `f ⊣ g`, given by the formulas of the first two claims,
commute.

Source statement: Let $F\colon \mathcal{C}\leftrightarrows \mathcal{D}\colon G$ be opposing
$1$-morphisms in a $2$-category $\mathcal{T}$. [...] These two actions commute, by the interchange
law. -/
@[paper GL26 "C.2" "(the actions commute)"]
theorem exists_mulAction_aut_autOp_smulCommClass :
    ∃ (_ : MulAction (Aut g) (CategoryTheory.Bicategory.Adjunction f g))
      (_ : MulAction (Aut f)ᵐᵒᵖ (CategoryTheory.Bicategory.Adjunction f g)),
      (∀ (β : Aut g) (adj : CategoryTheory.Bicategory.Adjunction f g),
        (β • adj).unit = adj.unit ≫ f ◁ β.asIso.hom ∧
          (β • adj).counit = β.asIso.inv ▷ f ≫ adj.counit) ∧
      (∀ (α : (Aut f)ᵐᵒᵖ) (adj : CategoryTheory.Bicategory.Adjunction f g),
        (α • adj).unit = adj.unit ≫ α.unop.asIso.inv ▷ g ∧
          (α • adj).counit = g ◁ α.unop.asIso.hom ≫ adj.counit) ∧
      SMulCommClass (Aut g) (Aut f)ᵐᵒᵖ (CategoryTheory.Bicategory.Adjunction f g) :=
  ⟨instMulActionAutAdjunction, instMulActionAutOpAdjunction,
    fun _ _ ↦ ⟨twist_unit _ _, twist_counit _ _⟩,
    fun _ _ ↦ ⟨twistLeft_unit _ _, twistLeft_counit _ _⟩, inferInstance⟩

end Bicategorical

/-! ### Lemma C.1 in `Triang` -/

namespace Triang

open CategoryTheory.Bicategory

variable {X Y : TriangCat.{v, u}} {f : X ⟶ Y} {g : Y ⟶ X}

/-- **Lemma C.1** (`cmp:lem:units`) in `𝒯 = Triang` (Definition B.8, `def:triang`), for two
triadjunctions `adj, adj' : f ⊣ g` (adjunctions in the 2-category `Triang`, Definition B.9):
(1) for an invertible 2-morphism `β : g ≅ g` of `Triang` (a trinatural automorphism),
`Bicategorical.twist adj β` is a triadjunction with unit `(βF) ∘ η` and counit `ε ∘ (Fβ⁻¹)`;
(2) `β = (Gε) ∘ (η'G)` is an invertible 2-morphism of `Triang`, and it is the unique one with
`η' = (βF) ∘ η`, equivalently `ε' = ε ∘ (Fβ⁻¹)`. -/
@[paper GL26 "cmp:lem:units" "in Triang"]
theorem twist_and_unitsComparisonIso_spec (adj adj' : Bicategory.Adjunction f g) :
    (∀ β : g ≅ g, (Bicategorical.twist adj β).unit = adj.unit ≫ f ◁ β.hom ∧
      (Bicategorical.twist adj β).counit = β.inv ▷ f ≫ adj.counit) ∧
    IsIso (Bicategorical.unitsComparison adj adj') ∧
    adj'.unit = adj.unit ≫ f ◁ (Bicategorical.unitsComparisonIso adj adj').hom ∧
    adj'.counit = (Bicategorical.unitsComparisonIso adj adj').inv ▷ f ≫ adj.counit ∧
    ∀ γ : g ≅ g,
      (adj'.unit = adj.unit ≫ f ◁ γ.hom ↔ γ.hom = Bicategorical.unitsComparison adj adj') ∧
      (adj'.counit = γ.inv ▷ f ≫ adj.counit ↔
        γ.hom = Bicategorical.unitsComparison adj adj') :=
  ⟨fun β ↦ ⟨Bicategorical.twist_unit adj β, Bicategorical.twist_counit adj β⟩,
    Bicategorical.unitsComparisonIso_spec adj adj'⟩

/-- The comparison `β` of two triadjunctions is, under the forgetful 2-functor to `Cat`, the
comparison `DCAG.CategoricalPreliminaries.Adjunction.unitsComparison` of the underlying
adjunctions. -/
@[simp]
theorem unitsComparison_τ (adj adj' : Bicategory.Adjunction f g) :
    (Bicategorical.unitsComparison adj adj').τ =
      DCAG.CategoricalPreliminaries.Adjunction.unitsComparison (Adjunction.toCat adj)
        (Adjunction.toCat adj') := by
  ext c
  simp [Bicategorical.unitsComparison_eq]

end Triang

/-! ### Lemma C.1 in `Triang`, in terms of functors -/

namespace Adjunction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasShift C ℤ] [HasShift D ℤ] {F : C ⥤ D} {G : D ⥤ C} [F.CommShift ℤ] [G.CommShift ℤ]

/-- **Lemma C.1 (1)** (`cmp:lem:units`) in `Triang`: if the unit and counit of `F ⊣ G` commute
with the shifts and `β : G ≅ G` does, then so do the unit `(βF) ∘ η` and counit `ε ∘ (Fβ⁻¹)` of
the twisted adjunction. -/
instance instCommShiftTwist (adj : F ⊣ G) [adj.CommShift ℤ] (β : G ≅ G)
    [NatTrans.CommShift β.hom ℤ] : (twist adj β).CommShift ℤ :=
  CategoryTheory.Adjunction.CommShift.mk' _ ℤ
    (inferInstanceAs (NatTrans.CommShift (adj.unit ≫ whiskerLeft F β.hom) ℤ))

omit [HasShift C ℤ] [HasShift D ℤ] [F.CommShift ℤ] [G.CommShift ℤ] in
/-- `unitsComparison adj adj'` is the composite `(Gε) ∘ (η'G)` of whiskerings, with the
unitors and associator of `Cat`. -/
theorem unitsComparison_eq (adj adj' : F ⊣ G) :
    unitsComparison adj adj' = G.rightUnitor.inv ≫ whiskerLeft G adj'.unit ≫
      (Functor.associator G F G).inv ≫ whiskerRight adj.counit G ≫ G.leftUnitor.hom := by
  ext Y; simp

/-- **Lemma C.1 (2)** (`cmp:lem:units`) in `Triang`: the comparison `β = (Gε) ∘ (η'G)` of two
adjunction structures on `F ⊣ G` whose units and counits commute with the shifts commutes with
the shifts, i.e. is a (trinatural) 2-morphism of `Triang`. -/
instance instCommShiftUnitsComparison (adj adj' : F ⊣ G) [adj.CommShift ℤ] [adj'.CommShift ℤ] :
    NatTrans.CommShift (unitsComparison adj adj') ℤ := by
  rw [unitsComparison_eq]; infer_instance

end Adjunction

/-! ### Remark C.5: the cones of the unit and counit do not depend on the adjunction data -/

namespace Adjunction

open Pretriangulated

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {F : C ⥤ D} {G : D ⥤ C}

section Unit

variable [Limits.HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- For two adjunction structures on `F ⊣ G` with `C` pretriangulated, distinguished triangles on
the units `η_X` and `η'_X` are isomorphic: the two units differ by the automorphism
`β = (Gε) ∘ (η'G)` of `G` (Lemma C.1 (2)). -/
private theorem nonempty_iso_triangle_unit (adj adj' : F ⊣ G) (X : C) {Z Z' : C}
    {v : G.obj (F.obj X) ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧} {v' : G.obj (F.obj X) ⟶ Z'}
    {w' : Z' ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk (adj.unit.app X) v w ∈ distTriang C)
    (hT' : Triangle.mk (adj'.unit.app X) v' w' ∈ distTriang C) :
    Nonempty (Triangle.mk (adj.unit.app X) v w ≅ Triangle.mk (adj'.unit.app X) v' w') := by
  have h := congrArg (fun η ↦ η.app X) (unitsComparisonIso_spec adj adj').2.1
  obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _ _ hT hT'
    (Arrow.isoMk (Iso.refl X) ((unitsComparisonIso adj adj').app (F.obj X))
      (by simpa using h))
  exact ⟨e⟩

end Unit

section Counit

variable [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- For two adjunction structures on `F ⊣ G` with `D` pretriangulated, distinguished triangles on
the counits `ε_Y` and `ε'_Y` are isomorphic: `ε' = ε ∘ (Fβ⁻¹)` for the automorphism `β` of `G` of
Lemma C.1 (2). -/
private theorem nonempty_iso_triangle_counit (adj adj' : F ⊣ G) (Y : D) {Z Z' : D}
    {v : Y ⟶ Z} {w : Z ⟶ (F.obj (G.obj Y))⟦(1 : ℤ)⟧} {v' : Y ⟶ Z'}
    {w' : Z' ⟶ (F.obj (G.obj Y))⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (adj.counit.app Y) v w ∈ distTriang D)
    (hT' : Triangle.mk (adj'.counit.app Y) v' w' ∈ distTriang D) :
    Nonempty (Triangle.mk (adj.counit.app Y) v w ≅ Triangle.mk (adj'.counit.app Y) v' w') := by
  obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _ _ hT hT'
    (Arrow.isoMk (F.mapIso ((unitsComparisonIso adj adj').app Y)) (Iso.refl Y) (by simp))
  exact ⟨e⟩

end Counit

variable [Limits.HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Remark C.5** (`cmp:rem:enhanced`), the consequence of Lemma C.1 (2) it states: changing the
adjunction data of `F ⊣ G` preserves the cones of its unit and counit up to isomorphism.  For two
adjunction structures `(η, ε)` and `(η', ε')` on `F ⊣ G` between pretriangulated categories,
distinguished triangles on `η_X` and `η'_X` are isomorphic, and so are distinguished triangles on
`ε_Y` and `ε'_Y`.

Source statement: By \Cref{cmp:lem:units}\eqref{cmp:lem:units2}, changing the adjunction data
preserves the cones of its unit and counit up to isomorphism. -/
@[paper GL26 "cmp:rem:enhanced" "(cones of the unit and counit)"]
theorem nonempty_iso_triangle_unit_and_counit (adj adj' : F ⊣ G) :
    (∀ (X : C) (Z Z' : C) (v : G.obj (F.obj X) ⟶ Z) (w : Z ⟶ X⟦(1 : ℤ)⟧)
      (v' : G.obj (F.obj X) ⟶ Z') (w' : Z' ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk (adj.unit.app X) v w ∈ distTriang C →
      Triangle.mk (adj'.unit.app X) v' w' ∈ distTriang C →
      Nonempty (Triangle.mk (adj.unit.app X) v w ≅ Triangle.mk (adj'.unit.app X) v' w')) ∧
    ∀ (Y : D) (Z Z' : D) (v : Y ⟶ Z) (w : Z ⟶ (F.obj (G.obj Y))⟦(1 : ℤ)⟧)
      (v' : Y ⟶ Z') (w' : Z' ⟶ (F.obj (G.obj Y))⟦(1 : ℤ)⟧),
      Triangle.mk (adj.counit.app Y) v w ∈ distTriang D →
      Triangle.mk (adj'.counit.app Y) v' w' ∈ distTriang D →
      Nonempty (Triangle.mk (adj.counit.app Y) v w ≅ Triangle.mk (adj'.counit.app Y) v' w') :=
  ⟨fun X _ _ _ _ _ _ hT hT' ↦ nonempty_iso_triangle_unit adj adj' X hT hT',
    fun Y _ _ _ _ _ _ hT hT' ↦ nonempty_iso_triangle_counit adj adj' Y hT hT'⟩

end Adjunction

end DCAG.CategoricalPreliminaries
