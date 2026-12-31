/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/BaseChangePathComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-!
# Composites of derived base change isomorphisms

Let `Q₀ : C₀ ⥤ D₀` and `P₀ : H₀ ⥤ E₀` be localization functors, let `A₀ : C₀ ⥤ H₀` be a functor and
`Φ₀ : D₀ ⥤ E₀` its derived functor, with `e₀ : Q₀ ⋙ Φ₀ ≅ A₀ ⋙ P₀`. The same is given with the
indices `1` and `2`. An edge from `0` to `1` consists of

* a functor `x₁ : C₀ ⥤ C₁` with its derived functor `X₁` and `κ₁ : Q₀ ⋙ X₁ ⟶ x₁ ⋙ Q₁`,
* a functor `p₁ : H₀ ⥤ H₁` with its derived functor `L₁` and `ℓ₁ : P₀ ⋙ L₁ ⟶ p₁ ⋙ P₁`,
* a morphism `ρ₁ : A₀ ⋙ p₁ ⟶ x₁ ⋙ A₁` and the isomorphism `β₁ : Φ₀ ⋙ L₁ ≅ X₁ ⋙ Φ₁` that it induces.

The isomorphisms `β` along a path of two edges have a composite. If the composites of the `ρ` along
two paths with the same ends differ by an endomorphism `τ` of the identity, then those of the `β`
differ by the endomorphism `t` that `τ` induces.

## Main definitions

* `DCAG.CategoryTheory.BaseChange.edgeComparison`: the comparison morphism of an edge.

## Main results

* `DCAG.CategoryTheory.BaseChange.path_comp_comparison`: the composite of the `β` along a path in
  terms of the `ρ`.
* `DCAG.CategoryTheory.BaseChange.paths_comp_eq`: the statement on two paths.
* `DCAG.CategoryTheory.BaseChange.paths_comp_eq_congr`: its form for derived functors with indices
  that are equal, but not by definition.
-/

@[expose] public section

open CategoryTheory

namespace DCAG.CategoryTheory.BaseChange

section Path

variable {C₀ C₁ C₂ D₀ D₁ D₂ H₀ H₁ H₂ E₀ E₁ E₂ : Type*} [Category C₀] [Category C₁]
  [Category C₂] [Category D₀] [Category D₁] [Category D₂] [Category H₀] [Category H₁]
  [Category H₂] [Category E₀] [Category E₁] [Category E₂]
  {Q₀ : C₀ ⥤ D₀} {Q₁ : C₁ ⥤ D₁} {Q₂ : C₂ ⥤ D₂} {P₀ : H₀ ⥤ E₀} {P₁ : H₁ ⥤ E₁} {P₂ : H₂ ⥤ E₂}
  {A₀ : C₀ ⥤ H₀} {A₁ : C₁ ⥤ H₁} {A₂ : C₂ ⥤ H₂} {Φ₀ : D₀ ⥤ E₀} {Φ₁ : D₁ ⥤ E₁} {Φ₂ : D₂ ⥤ E₂}
  {e₀ : Q₀ ⋙ Φ₀ ≅ A₀ ⋙ P₀} {e₁ : Q₁ ⋙ Φ₁ ≅ A₁ ⋙ P₁} {e₂ : Q₂ ⋙ Φ₂ ≅ A₂ ⋙ P₂}
  {x₁ : C₀ ⥤ C₁} {x₂ : C₁ ⥤ C₂} {x : C₀ ⥤ C₂} {X₁ : D₀ ⥤ D₁} {X₂ : D₁ ⥤ D₂} {X : D₀ ⥤ D₂}
  {κ₁ : Q₀ ⋙ X₁ ⟶ x₁ ⋙ Q₁} {κ₂ : Q₁ ⋙ X₂ ⟶ x₂ ⋙ Q₂} {κ : Q₀ ⋙ X ⟶ x ⋙ Q₂}
  {σ : x₁ ⋙ x₂ ⟶ x} {ε : X₁ ⋙ X₂ ⟶ X}
  {p₁ : H₀ ⥤ H₁} {p₂ : H₁ ⥤ H₂} {L₁ : E₀ ⥤ E₁} {L₂ : E₁ ⥤ E₂}
  {ℓ₁ : P₀ ⋙ L₁ ⟶ p₁ ⋙ P₁} {ℓ₂ : P₁ ⋙ L₂ ⟶ p₂ ⋙ P₂}
  {ρ₁ : A₀ ⋙ p₁ ⟶ x₁ ⋙ A₁} {ρ₂ : A₁ ⋙ p₂ ⟶ x₂ ⋙ A₂}
  {β₁ : Φ₀ ⋙ L₁ ≅ X₁ ⋙ Φ₁} {β₂ : Φ₁ ⋙ L₂ ≅ X₂ ⋙ Φ₂}

/-- The comparison morphism of an edge, from `Q₀ ⋙ Φ₀ ⋙ L₁` to `x₁ ⋙ Q₁ ⋙ Φ₁`, given by `ℓ₁` and
`ρ₁`. -/
def edgeComparison (e₀ : Q₀ ⋙ Φ₀ ≅ A₀ ⋙ P₀) (L₁ : E₀ ⥤ E₁) (ℓ₁ : P₀ ⋙ L₁ ⟶ p₁ ⋙ P₁)
    (ρ₁ : A₀ ⋙ p₁ ⟶ x₁ ⋙ A₁) (e₁ : Q₁ ⋙ Φ₁ ≅ A₁ ⋙ P₁) :
    Q₀ ⋙ (Φ₀ ⋙ L₁) ⟶ (x₁ ⋙ Q₁) ⋙ Φ₁ :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight e₀.hom L₁ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft A₀ ℓ₁ ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ρ₁ P₁ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft x₁ e₁.inv ≫
    (Functor.associator _ _ _).inv

omit [Category C₂] [Category D₂] [Category H₂] [Category E₂] in
/-- The components of the comparison morphism of an edge. -/
theorem edgeComparison_app (e₀ : Q₀ ⋙ Φ₀ ≅ A₀ ⋙ P₀) (L₁ : E₀ ⥤ E₁)
    (ℓ₁ : P₀ ⋙ L₁ ⟶ p₁ ⋙ P₁) (ρ₁ : A₀ ⋙ p₁ ⟶ x₁ ⋙ A₁) (e₁ : Q₁ ⋙ Φ₁ ≅ A₁ ⋙ P₁) (K : C₀) :
    (edgeComparison e₀ L₁ ℓ₁ ρ₁ e₁).app K =
      L₁.map (e₀.hom.app K) ≫ ℓ₁.app (A₀.obj K) ≫ P₁.map (ρ₁.app K) ≫ e₁.inv.app (x₁.obj K) := by
  simp [edgeComparison]

/-- The composite of the isomorphisms `β₁` and `β₂` along a path is given by the comparison
morphisms `ℓ₁` and `ℓ₂` and the composite of `ρ₁` and `ρ₂`, after composition with `κ`. -/
theorem path_comp_comparison
    (hε : ∀ K, ε.app (Q₀.obj K) ≫ κ.app K =
      X₂.map (κ₁.app K) ≫ κ₂.app (x₁.obj K) ≫ Q₂.map (σ.app K))
    (hβ₁ : ∀ K, β₁.hom.app (Q₀.obj K) ≫ Φ₁.map (κ₁.app K) =
      L₁.map (e₀.hom.app K) ≫ ℓ₁.app (A₀.obj K) ≫ P₁.map (ρ₁.app K) ≫
        e₁.inv.app (x₁.obj K))
    (hβ₂ : ∀ K, β₂.hom.app (Q₁.obj K) ≫ Φ₂.map (κ₂.app K) =
      L₂.map (e₁.hom.app K) ≫ ℓ₂.app (A₁.obj K) ≫ P₂.map (ρ₂.app K) ≫
        e₂.inv.app (x₂.obj K))
    (K : C₀) :
    L₂.map (β₁.hom.app (Q₀.obj K)) ≫ β₂.hom.app (X₁.obj (Q₀.obj K)) ≫
        Φ₂.map (ε.app (Q₀.obj K)) ≫ Φ₂.map (κ.app K) =
      L₂.map (L₁.map (e₀.hom.app K)) ≫ L₂.map (ℓ₁.app (A₀.obj K)) ≫
        ℓ₂.app (p₁.obj (A₀.obj K)) ≫
        P₂.map (p₂.map (ρ₁.app K) ≫ ρ₂.app (x₁.obj K) ≫ A₂.map (σ.app K)) ≫
        e₂.inv.app (x.obj K) := by
  have s₁ : Φ₂.map (ε.app (Q₀.obj K)) ≫ Φ₂.map (κ.app K) =
      Φ₂.map (X₂.map (κ₁.app K)) ≫ Φ₂.map (κ₂.app (x₁.obj K)) ≫
        Φ₂.map (Q₂.map (σ.app K)) := by
    rw [← Φ₂.map_comp, hε, Φ₂.map_comp, Φ₂.map_comp]
  have s₂ : β₂.hom.app (X₁.obj (Q₀.obj K)) ≫ Φ₂.map (X₂.map (κ₁.app K)) =
      L₂.map (Φ₁.map (κ₁.app K)) ≫ β₂.hom.app (Q₁.obj (x₁.obj K)) :=
    (β₂.hom.naturality (κ₁.app K)).symm
  have s₄ : L₂.map (β₁.hom.app (Q₀.obj K)) ≫ L₂.map (Φ₁.map (κ₁.app K)) ≫
      L₂.map (e₁.hom.app (x₁.obj K)) =
      L₂.map (L₁.map (e₀.hom.app K)) ≫ L₂.map (ℓ₁.app (A₀.obj K)) ≫
        L₂.map (P₁.map (ρ₁.app K)) := by
    simp only [← L₂.map_comp, ← Category.assoc]
    rw [hβ₁ K]
    simp only [Category.assoc, Iso.inv_hom_id_app, Functor.comp_obj, Category.comp_id]
  have s₅ : L₂.map (P₁.map (ρ₁.app K)) ≫ ℓ₂.app (A₁.obj (x₁.obj K)) =
      ℓ₂.app (p₁.obj (A₀.obj K)) ≫ P₂.map (p₂.map (ρ₁.app K)) :=
    ℓ₂.naturality (ρ₁.app K)
  have s₆ : e₂.inv.app (x₂.obj (x₁.obj K)) ≫ Φ₂.map (Q₂.map (σ.app K)) =
      P₂.map (A₂.map (σ.app K)) ≫ e₂.inv.app (x.obj K) :=
    (e₂.inv.naturality (σ.app K)).symm
  have hβ₂' : β₂.hom.app (Q₁.obj (x₁.obj K)) ≫ Φ₂.map (κ₂.app (x₁.obj K)) =
      L₂.map (e₁.hom.app (x₁.obj K)) ≫ ℓ₂.app (A₁.obj (x₁.obj K)) ≫
        P₂.map (ρ₂.app (x₁.obj K)) ≫ e₂.inv.app (x₂.obj (x₁.obj K)) := hβ₂ (x₁.obj K)
  rw [s₁, reassoc_of% s₂, reassoc_of% hβ₂', s₆, reassoc_of% s₄, reassoc_of% s₅]
  simp only [Functor.map_comp, Category.assoc]

/-- The composite of the isomorphisms `β₁` and `β₂` along a path. -/
private def pathHom (β₁ : Φ₀ ⋙ L₁ ≅ X₁ ⋙ Φ₁) (β₂ : Φ₁ ⋙ L₂ ≅ X₂ ⋙ Φ₂) (ε : X₁ ⋙ X₂ ⟶ X) :
    Φ₀ ⋙ L₁ ⋙ L₂ ⟶ X ⋙ Φ₂ :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight β₁.hom L₂ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft X₁ β₂.hom ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ε Φ₂

@[simp]
private lemma pathHom_app (N : D₀) : (pathHom β₁ β₂ ε).app N =
    L₂.map (β₁.hom.app N) ≫ β₂.hom.app (X₁.obj N) ≫ Φ₂.map (ε.app N) := by
  simp [pathHom]

end Path

section TwoPaths

variable {C₀ C₁ C₂ C₁' D₀ D₁ D₂ D₁' H₀ H₁ H₂ H₁' E₀ E₁ E₂ E₁' : Type*} [Category C₀]
  [Category C₁] [Category C₂] [Category C₁'] [Category D₀] [Category D₁] [Category D₂]
  [Category D₁'] [Category H₀] [Category H₁] [Category H₂] [Category H₁'] [Category E₀]
  [Category E₁] [Category E₂] [Category E₁']
  {Q₀ : C₀ ⥤ D₀} {Q₁ : C₁ ⥤ D₁} {Q₂ : C₂ ⥤ D₂} {Q₁' : C₁' ⥤ D₁'}
  {P₀ : H₀ ⥤ E₀} {P₁ : H₁ ⥤ E₁} {P₂ : H₂ ⥤ E₂} {P₁' : H₁' ⥤ E₁'}
  {A₀ : C₀ ⥤ H₀} {A₁ : C₁ ⥤ H₁} {A₂ : C₂ ⥤ H₂} {A₁' : C₁' ⥤ H₁'}
  {Φ₀ : D₀ ⥤ E₀} {Φ₁ : D₁ ⥤ E₁} {Φ₂ : D₂ ⥤ E₂} {Φ₁' : D₁' ⥤ E₁'}
  {e₀ : Q₀ ⋙ Φ₀ ≅ A₀ ⋙ P₀} {e₁ : Q₁ ⋙ Φ₁ ≅ A₁ ⋙ P₁} {e₂ : Q₂ ⋙ Φ₂ ≅ A₂ ⋙ P₂}
  {e₁' : Q₁' ⋙ Φ₁' ≅ A₁' ⋙ P₁'}
  {x₁ : C₀ ⥤ C₁} {x₂ : C₁ ⥤ C₂} {x₁' : C₀ ⥤ C₁'} {x₂' : C₁' ⥤ C₂} {x : C₀ ⥤ C₂}
  {X₁ : D₀ ⥤ D₁} {X₂ : D₁ ⥤ D₂} {X₁' : D₀ ⥤ D₁'} {X₂' : D₁' ⥤ D₂} {X : D₀ ⥤ D₂}
  {κ₁ : Q₀ ⋙ X₁ ⟶ x₁ ⋙ Q₁} {κ₂ : Q₁ ⋙ X₂ ⟶ x₂ ⋙ Q₂} {κ₁' : Q₀ ⋙ X₁' ⟶ x₁' ⋙ Q₁'}
  {κ₂' : Q₁' ⋙ X₂' ⟶ x₂' ⋙ Q₂} {κ : Q₀ ⋙ X ⟶ x ⋙ Q₂}
  {σ : x₁ ⋙ x₂ ⟶ x} {σ' : x₁' ⋙ x₂' ⟶ x} {ε : X₁ ⋙ X₂ ⟶ X} {ε' : X₁' ⋙ X₂' ⟶ X}
  {p₁ : H₀ ⥤ H₁} {p₂ : H₁ ⥤ H₂} {p₁' : H₀ ⥤ H₁'} {p₂' : H₁' ⥤ H₂} {pc : H₀ ⥤ H₂}
  {L₁ : E₀ ⥤ E₁} {L₂ : E₁ ⥤ E₂} {L₁' : E₀ ⥤ E₁'} {L₂' : E₁' ⥤ E₂} {Lc : E₀ ⥤ E₂}
  {ℓ₁ : P₀ ⋙ L₁ ⟶ p₁ ⋙ P₁} {ℓ₂ : P₁ ⋙ L₂ ⟶ p₂ ⋙ P₂} {ℓ₁' : P₀ ⋙ L₁' ⟶ p₁' ⋙ P₁'}
  {ℓ₂' : P₁' ⋙ L₂' ⟶ p₂' ⋙ P₂} {ℓc : P₀ ⋙ Lc ⟶ pc ⋙ P₂}
  {ρ₁ : A₀ ⋙ p₁ ⟶ x₁ ⋙ A₁} {ρ₂ : A₁ ⋙ p₂ ⟶ x₂ ⋙ A₂} {ρ₁' : A₀ ⋙ p₁' ⟶ x₁' ⋙ A₁'}
  {ρ₂' : A₁' ⋙ p₂' ⟶ x₂' ⋙ A₂}
  {β₁ : Φ₀ ⋙ L₁ ≅ X₁ ⋙ Φ₁} {β₂ : Φ₁ ⋙ L₂ ≅ X₂ ⋙ Φ₂} {β₁' : Φ₀ ⋙ L₁' ≅ X₁' ⋙ Φ₁'}
  {β₂' : Φ₁' ⋙ L₂' ≅ X₂' ⋙ Φ₂}
  {g : L₁ ⋙ L₂ ≅ Lc} {g' : L₁' ⋙ L₂' ≅ Lc} {γ : p₁ ⋙ p₂ ≅ pc} {γ' : p₁' ⋙ p₂' ≅ pc}
  {t : 𝟭 D₂ ⟶ 𝟭 D₂} {τ : 𝟭 C₂ ⟶ 𝟭 C₂}

omit [Category C₀] [Category C₁] [Category C₂] [Category C₁'] [Category D₀] [Category D₁]
  [Category D₂] [Category D₁'] [Category H₁] [Category E₁] in
/-- If isomorphisms `g₁` and `g₂` of derived functors are induced by `γ₁` and `γ₂`, then `g₁ ≪≫ g₂`
is induced by `γ₁ ≪≫ γ₂`. -/
theorem trans_hom_app_comparison {Ld : E₀ ⥤ E₂} {pd : H₀ ⥤ H₂} {ℓd : P₀ ⋙ Ld ⟶ pd ⋙ P₂}
    (g₁ : L₁' ⋙ L₂' ≅ Ld) (g₂ : Ld ≅ Lc) (γ₁ : p₁' ⋙ p₂' ≅ pd) (γ₂ : pd ≅ pc)
    (h₁ : ∀ M, g₁.hom.app (P₀.obj M) ≫ ℓd.app M =
      L₂'.map (ℓ₁'.app M) ≫ ℓ₂'.app (p₁'.obj M) ≫ P₂.map (γ₁.hom.app M))
    (h₂ : ∀ M, g₂.hom.app (P₀.obj M) ≫ ℓc.app M = ℓd.app M ≫ P₂.map (γ₂.hom.app M)) (M : H₀) :
    (g₁ ≪≫ g₂).hom.app (P₀.obj M) ≫ ℓc.app M =
      L₂'.map (ℓ₁'.app M) ≫ ℓ₂'.app (p₁'.obj M) ≫ P₂.map ((γ₁ ≪≫ γ₂).hom.app M) := by
  simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc, h₂ M, reassoc_of% (h₁ M),
    Functor.map_comp]

/-- The naturality of an isomorphism `g` that is induced by `γ`. -/
private theorem comp_map_comparison {Lx : E₀ ⥤ E₁} {Ly : E₁ ⥤ E₂} {px : H₀ ⥤ H₁} {py : H₁ ⥤ H₂}
    {ℓx : P₀ ⋙ Lx ⟶ px ⋙ P₁} {ℓy : P₁ ⋙ Ly ⟶ py ⋙ P₂} (g : Lx ⋙ Ly ≅ Lc) (γ : px ⋙ py ≅ pc)
    (hg : ∀ M, g.hom.app (P₀.obj M) ≫ ℓc.app M =
      Ly.map (ℓx.app M) ≫ ℓy.app (px.obj M) ≫ P₂.map (γ.hom.app M))
    {N : E₀} {M : H₀} (f : N ⟶ P₀.obj M) :
    Ly.map (Lx.map f) ≫ Ly.map (ℓx.app M) ≫ ℓy.app (px.obj M) =
      g.hom.app N ≫ Lc.map f ≫ ℓc.app M ≫ P₂.map (γ.inv.app M) := by
  have hn₀ := g.hom.naturality f
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn₀ ⊢
  rw [← reassoc_of% hn₀, reassoc_of% (hg M)]
  simp only [← P₂.map_comp, Iso.hom_inv_id_app, Functor.comp_obj,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- If the composites of the `ρ` along two paths differ by `τ`, and `τ` induces `t`, then the
composites of the `β` at `Q₀(K)` differ by `t`, after composition with `κ`. -/
theorem paths_comp_eq_app
    (ht : ∀ K, e₂.inv.app K ≫ Φ₂.map (t.app (Q₂.obj K)) = P₂.map (A₂.map (τ.app K)) ≫
      e₂.inv.app K)
    (hg : ∀ M, g.hom.app (P₀.obj M) ≫ ℓc.app M =
      L₂.map (ℓ₁.app M) ≫ ℓ₂.app (p₁.obj M) ≫ P₂.map (γ.hom.app M))
    (hg' : ∀ M, g'.hom.app (P₀.obj M) ≫ ℓc.app M =
      L₂'.map (ℓ₁'.app M) ≫ ℓ₂'.app (p₁'.obj M) ≫ P₂.map (γ'.hom.app M))
    (hρ : ∀ K, γ.inv.app (A₀.obj K) ≫ p₂.map (ρ₁.app K) ≫ ρ₂.app (x₁.obj K) ≫
        A₂.map (σ.app K) =
      γ'.inv.app (A₀.obj K) ≫ p₂'.map (ρ₁'.app K) ≫ ρ₂'.app (x₁'.obj K) ≫
        A₂.map (σ'.app K) ≫ A₂.map (τ.app (x.obj K)))
    (hε : ∀ K, ε.app (Q₀.obj K) ≫ κ.app K =
      X₂.map (κ₁.app K) ≫ κ₂.app (x₁.obj K) ≫ Q₂.map (σ.app K))
    (hβ₁ : ∀ K, β₁.hom.app (Q₀.obj K) ≫ Φ₁.map (κ₁.app K) =
      L₁.map (e₀.hom.app K) ≫ ℓ₁.app (A₀.obj K) ≫ P₁.map (ρ₁.app K) ≫
        e₁.inv.app (x₁.obj K))
    (hβ₂ : ∀ K, β₂.hom.app (Q₁.obj K) ≫ Φ₂.map (κ₂.app K) =
      L₂.map (e₁.hom.app K) ≫ ℓ₂.app (A₁.obj K) ≫ P₂.map (ρ₂.app K) ≫
        e₂.inv.app (x₂.obj K))
    (hε' : ∀ K, ε'.app (Q₀.obj K) ≫ κ.app K =
      X₂'.map (κ₁'.app K) ≫ κ₂'.app (x₁'.obj K) ≫ Q₂.map (σ'.app K))
    (hβ₁' : ∀ K, β₁'.hom.app (Q₀.obj K) ≫ Φ₁'.map (κ₁'.app K) =
      L₁'.map (e₀.hom.app K) ≫ ℓ₁'.app (A₀.obj K) ≫ P₁'.map (ρ₁'.app K) ≫
        e₁'.inv.app (x₁'.obj K))
    (hβ₂' : ∀ K, β₂'.hom.app (Q₁'.obj K) ≫ Φ₂.map (κ₂'.app K) =
      L₂'.map (e₁'.hom.app K) ≫ ℓ₂'.app (A₁'.obj K) ≫ P₂.map (ρ₂'.app K) ≫
        e₂.inv.app (x₂'.obj K))
    (K : C₀) :
    (L₂.map (β₁.hom.app (Q₀.obj K)) ≫ β₂.hom.app (X₁.obj (Q₀.obj K)) ≫
        Φ₂.map (ε.app (Q₀.obj K))) ≫ Φ₂.map (κ.app K) =
      (g.hom.app (Φ₀.obj (Q₀.obj K)) ≫ g'.inv.app (Φ₀.obj (Q₀.obj K)) ≫
        L₂'.map (β₁'.hom.app (Q₀.obj K)) ≫ β₂'.hom.app (X₁'.obj (Q₀.obj K)) ≫
        Φ₂.map (ε'.app (Q₀.obj K)) ≫ Φ₂.map (t.app (X.obj (Q₀.obj K)))) ≫
          Φ₂.map (κ.app K) := by
  have ha := path_comp_comparison hε hβ₁ hβ₂ K
  have hb := path_comp_comparison hε' hβ₁' hβ₂' K
  have hn : Φ₂.map (t.app (X.obj (Q₀.obj K))) ≫ Φ₂.map (κ.app K) =
      Φ₂.map (κ.app K) ≫ Φ₂.map (t.app (Q₂.obj (x.obj K))) := by
    rw [← Φ₂.map_comp, ← Φ₂.map_comp]
    exact congrArg Φ₂.map (t.naturality (κ.app K)).symm
  simp only [Category.assoc] at ha hb ⊢
  rw [ha, hn, reassoc_of% hb, reassoc_of% (comp_map_comparison g γ hg (e₀.hom.app K)),
    reassoc_of% (comp_map_comparison g' γ' hg' (e₀.hom.app K)), Iso.inv_hom_id_app_assoc,
    ht, ← P₂.map_comp_assoc, ← P₂.map_comp_assoc, ← P₂.map_comp_assoc]
  have := hρ K
  simp only [Category.assoc] at this ⊢
  rw [this]

/-- Let `X ⋙ Φ₂` be a left derived functor through `κ`. If the composites of the `ρ` along two paths
differ by `τ`, and `τ` induces `t`, then the composites of the `β` differ by `t`. -/
theorem paths_comp_eq (W : MorphismProperty C₀) [Q₀.IsLocalization W]
    (hX : (X ⋙ Φ₂).IsLeftDerivedFunctor ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight κ Φ₂) W)
    (ht : ∀ K, e₂.inv.app K ≫ Φ₂.map (t.app (Q₂.obj K)) = P₂.map (A₂.map (τ.app K)) ≫
      e₂.inv.app K)
    (hg : ∀ M, g.hom.app (P₀.obj M) ≫ ℓc.app M =
      L₂.map (ℓ₁.app M) ≫ ℓ₂.app (p₁.obj M) ≫ P₂.map (γ.hom.app M))
    (hg' : ∀ M, g'.hom.app (P₀.obj M) ≫ ℓc.app M =
      L₂'.map (ℓ₁'.app M) ≫ ℓ₂'.app (p₁'.obj M) ≫ P₂.map (γ'.hom.app M))
    (hρ : ∀ K, γ.inv.app (A₀.obj K) ≫ p₂.map (ρ₁.app K) ≫ ρ₂.app (x₁.obj K) ≫
        A₂.map (σ.app K) =
      γ'.inv.app (A₀.obj K) ≫ p₂'.map (ρ₁'.app K) ≫ ρ₂'.app (x₁'.obj K) ≫
        A₂.map (σ'.app K) ≫ A₂.map (τ.app (x.obj K)))
    (hε : ∀ K, ε.app (Q₀.obj K) ≫ κ.app K =
      X₂.map (κ₁.app K) ≫ κ₂.app (x₁.obj K) ≫ Q₂.map (σ.app K))
    (hβ₁ : ∀ K, β₁.hom.app (Q₀.obj K) ≫ Φ₁.map (κ₁.app K) =
      L₁.map (e₀.hom.app K) ≫ ℓ₁.app (A₀.obj K) ≫ P₁.map (ρ₁.app K) ≫
        e₁.inv.app (x₁.obj K))
    (hβ₂ : ∀ K, β₂.hom.app (Q₁.obj K) ≫ Φ₂.map (κ₂.app K) =
      L₂.map (e₁.hom.app K) ≫ ℓ₂.app (A₁.obj K) ≫ P₂.map (ρ₂.app K) ≫
        e₂.inv.app (x₂.obj K))
    (hε' : ∀ K, ε'.app (Q₀.obj K) ≫ κ.app K =
      X₂'.map (κ₁'.app K) ≫ κ₂'.app (x₁'.obj K) ≫ Q₂.map (σ'.app K))
    (hβ₁' : ∀ K, β₁'.hom.app (Q₀.obj K) ≫ Φ₁'.map (κ₁'.app K) =
      L₁'.map (e₀.hom.app K) ≫ ℓ₁'.app (A₀.obj K) ≫ P₁'.map (ρ₁'.app K) ≫
        e₁'.inv.app (x₁'.obj K))
    (hβ₂' : ∀ K, β₂'.hom.app (Q₁'.obj K) ≫ Φ₂.map (κ₂'.app K) =
      L₂'.map (e₁'.hom.app K) ≫ ℓ₂'.app (A₁'.obj K) ≫ P₂.map (ρ₂'.app K) ≫
        e₂.inv.app (x₂'.obj K))
    (N : D₀) :
    L₂.map (β₁.hom.app N) ≫ β₂.hom.app (X₁.obj N) ≫ Φ₂.map (ε.app N) =
      g.hom.app (Φ₀.obj N) ≫ g'.inv.app (Φ₀.obj N) ≫ L₂'.map (β₁'.hom.app N) ≫
        β₂'.hom.app (X₁'.obj N) ≫ Φ₂.map (ε'.app N) ≫ Φ₂.map (t.app (X.obj N)) := by
  let δ₁ : Φ₀ ⋙ L₁ ⋙ L₂ ⟶ X ⋙ Φ₂ := pathHom β₁ β₂ ε
  let δ₂ : Φ₀ ⋙ L₁ ⋙ L₂ ⟶ X ⋙ Φ₂ := Functor.whiskerLeft Φ₀ (g.hom ≫ g'.inv) ≫
    pathHom β₁' β₂' ε' ≫ Functor.whiskerRight (X.rightUnitor.inv ≫ Functor.whiskerLeft X t ≫
      X.rightUnitor.hom) Φ₂
  have key : δ₁ = δ₂ := by
    have := hX
    refine Functor.leftDerived_ext (X ⋙ Φ₂) ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight κ Φ₂) W _ δ₁ δ₂ (NatTrans.ext (funext fun K ↦ ?_))
    simpa [δ₁, δ₂] using paths_comp_eq_app ht hg hg' hρ hε hβ₁ hβ₂ hε' hβ₁' hβ₂' K
  simpa [δ₁, δ₂] using NatTrans.congr_app key N

/-- The case of `paths_comp_eq` in which the isomorphism of the second path is a composite
`g₁ ≪≫ g₂`. -/
theorem paths_comp_eq_trans {Ld : E₀ ⥤ E₂} {pd : H₀ ⥤ H₂} {ℓd : P₀ ⋙ Ld ⟶ pd ⋙ P₂}
    {g₁ : L₁' ⋙ L₂' ≅ Ld} {g₂ : Ld ≅ Lc} {γ₁ : p₁' ⋙ p₂' ≅ pd} {γ₂ : pd ≅ pc}
    (W : MorphismProperty C₀) [Q₀.IsLocalization W]
    (hX : (X ⋙ Φ₂).IsLeftDerivedFunctor ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight κ Φ₂) W)
    (ht : ∀ K, e₂.inv.app K ≫ Φ₂.map (t.app (Q₂.obj K)) = P₂.map (A₂.map (τ.app K)) ≫
      e₂.inv.app K)
    (hg : ∀ M, g.hom.app (P₀.obj M) ≫ ℓc.app M =
      L₂.map (ℓ₁.app M) ≫ ℓ₂.app (p₁.obj M) ≫ P₂.map (γ.hom.app M))
    (h₁ : ∀ M, g₁.hom.app (P₀.obj M) ≫ ℓd.app M =
      L₂'.map (ℓ₁'.app M) ≫ ℓ₂'.app (p₁'.obj M) ≫ P₂.map (γ₁.hom.app M))
    (h₂ : ∀ M, g₂.hom.app (P₀.obj M) ≫ ℓc.app M = ℓd.app M ≫ P₂.map (γ₂.hom.app M))
    (hρ : ∀ K, γ.inv.app (A₀.obj K) ≫ p₂.map (ρ₁.app K) ≫ ρ₂.app (x₁.obj K) ≫
        A₂.map (σ.app K) =
      (γ₁ ≪≫ γ₂).inv.app (A₀.obj K) ≫ p₂'.map (ρ₁'.app K) ≫ ρ₂'.app (x₁'.obj K) ≫
        A₂.map (σ'.app K) ≫ A₂.map (τ.app (x.obj K)))
    (hε : ∀ K, ε.app (Q₀.obj K) ≫ κ.app K =
      X₂.map (κ₁.app K) ≫ κ₂.app (x₁.obj K) ≫ Q₂.map (σ.app K))
    (hβ₁ : ∀ K, β₁.hom.app (Q₀.obj K) ≫ Φ₁.map (κ₁.app K) =
      L₁.map (e₀.hom.app K) ≫ ℓ₁.app (A₀.obj K) ≫ P₁.map (ρ₁.app K) ≫
        e₁.inv.app (x₁.obj K))
    (hβ₂ : ∀ K, β₂.hom.app (Q₁.obj K) ≫ Φ₂.map (κ₂.app K) =
      L₂.map (e₁.hom.app K) ≫ ℓ₂.app (A₁.obj K) ≫ P₂.map (ρ₂.app K) ≫
        e₂.inv.app (x₂.obj K))
    (hε' : ∀ K, ε'.app (Q₀.obj K) ≫ κ.app K =
      X₂'.map (κ₁'.app K) ≫ κ₂'.app (x₁'.obj K) ≫ Q₂.map (σ'.app K))
    (hβ₁' : ∀ K, β₁'.hom.app (Q₀.obj K) ≫ Φ₁'.map (κ₁'.app K) =
      L₁'.map (e₀.hom.app K) ≫ ℓ₁'.app (A₀.obj K) ≫ P₁'.map (ρ₁'.app K) ≫
        e₁'.inv.app (x₁'.obj K))
    (hβ₂' : ∀ K, β₂'.hom.app (Q₁'.obj K) ≫ Φ₂.map (κ₂'.app K) =
      L₂'.map (e₁'.hom.app K) ≫ ℓ₂'.app (A₁'.obj K) ≫ P₂.map (ρ₂'.app K) ≫
        e₂.inv.app (x₂'.obj K))
    (N : D₀) :
    L₂.map (β₁.hom.app N) ≫ β₂.hom.app (X₁.obj N) ≫ Φ₂.map (ε.app N) =
      g.hom.app (Φ₀.obj N) ≫ (g₁ ≪≫ g₂).inv.app (Φ₀.obj N) ≫ L₂'.map (β₁'.hom.app N) ≫
        β₂'.hom.app (X₁'.obj N) ≫ Φ₂.map (ε'.app N) ≫ Φ₂.map (t.app (X.obj N)) :=
  paths_comp_eq W hX ht hg (trans_hom_app_comparison g₁ g₂ γ₁ γ₂ h₁ h₂) hρ hε hβ₁ hβ₂ hε' hβ₁'
    hβ₂' N

omit [Category C₁'] [Category D₁'] [Category H₁'] [Category E₁'] in
/-- For families `Lf` and `pf` of functors with comparison morphisms `ℓf` the isomorphism
`Lf s ≅ Lf s'` of an equality `s = s'` is induced by the one of `pf`. -/
theorem eqToIso_hom_app_comparison {T : Type*} (Lf : T → (E₀ ⥤ E₂)) (pf : T → (H₀ ⥤ H₂))
    (ℓf : ∀ s, P₀ ⋙ Lf s ⟶ pf s ⋙ P₂) {s s' : T} (w : s = s') (M : H₀) :
    (eqToIso (congrArg Lf w)).hom.app (P₀.obj M) ≫ (ℓf s').app M =
      (ℓf s).app M ≫ P₂.map ((eqToIso (congrArg pf w)).hom.app M) := by
  subst w
  simp

/-- The case of `paths_comp_eq` in which the derived functors of the composites belong to a family,
at indices `s` and `s'` with `s = s'`. -/
theorem paths_comp_eq_congr {T : Type*} (Lf : T → (E₀ ⥤ E₂)) (pf : T → (H₀ ⥤ H₂))
    (ℓf : ∀ s, P₀ ⋙ Lf s ⟶ pf s ⋙ P₂) {s s' : T} (w : s = s')
    {g : L₁ ⋙ L₂ ≅ Lf s'} {γ : p₁ ⋙ p₂ ≅ pf s'} {g₁ : L₁' ⋙ L₂' ≅ Lf s}
    {γ₁ : p₁' ⋙ p₂' ≅ pf s} {g' : L₁' ⋙ L₂' ≅ Lf s'} {γ' : p₁' ⋙ p₂' ≅ pf s'}
    (hg' : g' = g₁ ≪≫ eqToIso (congrArg Lf w)) (hγ' : γ' = γ₁ ≪≫ eqToIso (congrArg pf w))
    (W : MorphismProperty C₀) [Q₀.IsLocalization W]
    (hX : (X ⋙ Φ₂).IsLeftDerivedFunctor ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight κ Φ₂) W)
    (ht : ∀ K, e₂.inv.app K ≫ Φ₂.map (t.app (Q₂.obj K)) = P₂.map (A₂.map (τ.app K)) ≫
      e₂.inv.app K)
    (hg : ∀ M, g.hom.app (P₀.obj M) ≫ (ℓf s').app M =
      L₂.map (ℓ₁.app M) ≫ ℓ₂.app (p₁.obj M) ≫ P₂.map (γ.hom.app M))
    (h₁ : ∀ M, g₁.hom.app (P₀.obj M) ≫ (ℓf s).app M =
      L₂'.map (ℓ₁'.app M) ≫ ℓ₂'.app (p₁'.obj M) ≫ P₂.map (γ₁.hom.app M))
    (hρ : ∀ K, γ.inv.app (A₀.obj K) ≫ p₂.map (ρ₁.app K) ≫ ρ₂.app (x₁.obj K) ≫
        A₂.map (σ.app K) =
      γ'.inv.app (A₀.obj K) ≫ p₂'.map (ρ₁'.app K) ≫
        ρ₂'.app (x₁'.obj K) ≫ A₂.map (σ'.app K) ≫ A₂.map (τ.app (x.obj K)))
    (hε : ∀ K, ε.app (Q₀.obj K) ≫ κ.app K =
      X₂.map (κ₁.app K) ≫ κ₂.app (x₁.obj K) ≫ Q₂.map (σ.app K))
    (hβ₁ : ∀ K, β₁.hom.app (Q₀.obj K) ≫ Φ₁.map (κ₁.app K) =
      L₁.map (e₀.hom.app K) ≫ ℓ₁.app (A₀.obj K) ≫ P₁.map (ρ₁.app K) ≫
        e₁.inv.app (x₁.obj K))
    (hβ₂ : ∀ K, β₂.hom.app (Q₁.obj K) ≫ Φ₂.map (κ₂.app K) =
      L₂.map (e₁.hom.app K) ≫ ℓ₂.app (A₁.obj K) ≫ P₂.map (ρ₂.app K) ≫
        e₂.inv.app (x₂.obj K))
    (hε' : ∀ K, ε'.app (Q₀.obj K) ≫ κ.app K =
      X₂'.map (κ₁'.app K) ≫ κ₂'.app (x₁'.obj K) ≫ Q₂.map (σ'.app K))
    (hβ₁' : ∀ K, β₁'.hom.app (Q₀.obj K) ≫ Φ₁'.map (κ₁'.app K) =
      L₁'.map (e₀.hom.app K) ≫ ℓ₁'.app (A₀.obj K) ≫ P₁'.map (ρ₁'.app K) ≫
        e₁'.inv.app (x₁'.obj K))
    (hβ₂' : ∀ K, β₂'.hom.app (Q₁'.obj K) ≫ Φ₂.map (κ₂'.app K) =
      L₂'.map (e₁'.hom.app K) ≫ ℓ₂'.app (A₁'.obj K) ≫ P₂.map (ρ₂'.app K) ≫
        e₂.inv.app (x₂'.obj K))
    (N : D₀) :
    L₂.map (β₁.hom.app N) ≫ β₂.hom.app (X₁.obj N) ≫ Φ₂.map (ε.app N) =
      g.hom.app (Φ₀.obj N) ≫ g'.inv.app (Φ₀.obj N) ≫
        L₂'.map (β₁'.hom.app N) ≫ β₂'.hom.app (X₁'.obj N) ≫ Φ₂.map (ε'.app N) ≫
        Φ₂.map (t.app (X.obj N)) := by
  subst hg' hγ'
  exact paths_comp_eq_trans W hX ht hg h₁ (eqToIso_hom_app_comparison Lf pf ℓf w) hρ hε hβ₁ hβ₂
    hε' hβ₁' hβ₂' N

end TwoPaths

end DCAG.CategoryTheory.BaseChange
