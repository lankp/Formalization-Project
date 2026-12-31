/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.Mates.Calculus

/-!
# The components of the mate of a natural transformation

Let `F ⊣ G` and `F' ⊣ G'` be adjunctions, `H` and `K` functors between the sources and between the
targets of `F` and `F'`, and `α : F' ∘ H ⟶ K ∘ F` a natural transformation.  At an object `B`, the
mate `β : H ∘ G ⟶ G' ∘ K` of `α` is the adjoint of `K(ε_B) ∘ α_{G(B)}`.  It is compatible with the
units and with the counits, and it is an isomorphism if `H` and `K` are equivalences and `α` is an
isomorphism.

## Main results

* `DCAG.CategoricalPreliminaries.existsUnique_app_eq_homEquiv`: the adjoints of
  `K(ε_B) ∘ α_{G(B)}` form a natural transformation.
* `DCAG.CategoricalPreliminaries.map_mate_app_comp_counit`: the compatibility with the
  counits.
* `DCAG.CategoricalPreliminaries.map_unit_comp_mate_app`: the compatibility with the units.
* `DCAG.CategoricalPreliminaries.isIso_mate_of_isEquivalence`: the mate of an isomorphism
  is an isomorphism if `H` and `K` are equivalences.

## Implementation notes

Mathlib composes functors diagrammatically: `F' ∘ H` is `H ⋙ F'`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 2.3.

## Tags

mate, adjunction, unit, counit
-/

public section

namespace DCAG.CategoricalPreliminaries

open CategoryTheory CategoryTheory.Functor

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} {D : Type u₂} {C' : Type u₃} {D' : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} C'] [Category.{v₄} D']
  {F : C ⥤ D} {G : D ⥤ C} {F' : C' ⥤ D'} {G' : D' ⥤ C'} {H : C ⥤ C'} {K : D ⥤ D'}

/-- At an object `B`, the mate of `α` is the adjoint of `K(ε_B) ∘ α_{G(B)}`. -/
theorem mate_app_eq_homEquiv (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K) (B : D) :
    (mate adj adj' α).app B =
      adj'.homEquiv _ _ (α.app (G.obj B) ≫ K.map (adj.counit.app B)) := by
  simp [Adjunction.homEquiv_unit]

/-- **Lemma 2.3** (`lem:preliminaries-mates`), (1): the adjoints
`β_B : H(G(B)) ⟶ G'(K(B))` of the morphisms `K(ε_B) ∘ α_{G(B)}` form a natural transformation, the
mate of `α`.

Source statement: "The morphisms $\beta_B$ form a natural transformation
$\beta\colon H \circ G \to G^\prime \circ K$." -/
@[paper Lan26m "lem:preliminaries-mates-natural"]
theorem existsUnique_app_eq_homEquiv (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K) :
    ∃! β : G ⋙ H ⟶ K ⋙ G', ∀ B : D,
      β.app B = adj'.homEquiv _ _ (α.app (G.obj B) ≫ K.map (adj.counit.app B)) :=
  ⟨mate adj adj' α, mate_app_eq_homEquiv adj adj' α, fun _ hβ ↦
    NatTrans.ext (funext fun B ↦ (hβ B).trans (mate_app_eq_homEquiv adj adj' α B).symm)⟩

/-- **Lemma 2.3** (`lem:preliminaries-mates`), (2): the mate `β` of `α` satisfies
`ε'_{K(B)} ∘ F'(β_B) = K(ε_B) ∘ α_{G(B)}`.

Source statement: "For every object $B$ of $\mathcal{D}$, we have
$$\epsilon^\prime_{K(B)} \circ F^\prime(\beta_B) = K(\epsilon_B) \circ \alpha_{G(B)}.$$" -/
@[paper Lan26m "lem:preliminaries-mates-counit"]
theorem map_mate_app_comp_counit (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K) (B : D) :
    F'.map ((mate adj adj' α).app B) ≫ adj'.counit.app (K.obj B) =
      α.app (G.obj B) ≫ K.map (adj.counit.app B) := by
  rw [mate_eq_mateEquiv]
  exact mateEquiv_counit adj adj' α B

/-- **Lemma 2.3** (`lem:preliminaries-mates`), (3): the mate `β` of `α` satisfies
`β_{F(A)} ∘ H(η_A) = G'(α_A) ∘ η'_{H(A)}`.

Source statement: "For every object $A$ of $\mathcal{C}$, we have
$$\beta_{F(A)} \circ H(\eta_A) = G^\prime(\alpha_A) \circ \eta^\prime_{H(A)}.$$" -/
@[paper Lan26m "lem:preliminaries-mates-unit"]
theorem map_unit_comp_mate_app (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K) (A : C) :
    H.map (adj.unit.app A) ≫ (mate adj adj' α).app (F.obj A) =
      adj'.unit.app (H.obj A) ≫ G'.map (α.app A) := by
  rw [mate_eq_mateEquiv]
  exact unit_mateEquiv adj adj' α A

/-- **Lemma 2.3** (`lem:preliminaries-mates`), (4): if `H` and `K` are equivalences and `α` is an
isomorphism, then its mate is an isomorphism.

Source statement: "If $H$ and $K$ are equivalences and $\alpha$ is an isomorphism, then $\beta$ is
an isomorphism." -/
@[paper Lan26m "lem:preliminaries-mates-equivalence"]
theorem isIso_mate_of_isEquivalence (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K)
    [H.IsEquivalence] [K.IsEquivalence] [IsIso α] : IsIso (mate adj adj' α) :=
  (isIso_mate_iff_of_isEquivalence adj adj' α).2 inferInstance

end DCAG.CategoricalPreliminaries
