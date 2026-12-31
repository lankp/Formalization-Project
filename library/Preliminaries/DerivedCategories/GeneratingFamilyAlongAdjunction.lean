/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/GeneratingFamilyAlongAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.CoproductComparison

/-!
# Generating families and adjunctions

The representability theorem of Brown for triangulated categories assumes a family `E` of objects
with the following two properties.

1. Every nonzero object `L` has a nonzero morphism `E i ⟶ L`. 2. Every morphism from `E i` to a
countable coproduct `∐ Lₙ` factors as `E i ⟶ ∐ E (j n) ⟶ ∐ Lₙ`, where the second morphism is a
coproduct of morphisms `E (j n) ⟶ Lₙ`.

## Main results

* `CategoryTheory.exists_generating_family_of_adjunction`: let `Λ ⊣ Ψ` be an adjunction such that
  `Ψ` preserves countable coproducts and reflects zero objects. If `E` has the two properties, then
  so has the family `Λ(E i)`.
* `CategoryTheory.exists_generating_family_of_equivalence`: the same for an equivalence.

## References

* [Stacks Project, Tag 0GYG](https://stacks.math.columbia.edu/tag/0GYG)
* [Stacks Project, Tag 0GYH](https://stacks.math.columbia.edu/tag/0GYH)
-/

@[expose] public section

open CategoryTheory.Limits

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  [HasZeroMorphisms A] [HasZeroMorphisms B]
  [HasColimitsOfShape (Discrete ℕ) A] [HasColimitsOfShape (Discrete ℕ) B]

omit [HasZeroMorphisms A] [HasZeroMorphisms B] in
/-- Let `Λ ⊣ Ψ` be an adjunction such that both functors preserve countable coproducts, and let
`β n : X n ⟶ Ψ (K n)` be morphisms with the adjoints `β' n : Λ (X n) ⟶ K n`. The composite of the
coproduct of the `β n` with `∐ Ψ (K n) ⟶ Ψ (∐ K n)` is adjoint to the composite of
`Λ (∐ X n) ≅ ∐ Λ (X n)` with the coproduct of the `β' n`. -/
private lemma map_comp_sigmaComparison {Λ : B ⥤ A} {Ψ : A ⥤ B} (adj : Λ ⊣ Ψ) (X : ℕ → B)
    (K : ℕ → A) [IsIso (sigmaComparison Λ X)] (β : ∀ n, X n ⟶ Ψ.obj (K n)) :
    (Limits.Sigma.map β ≫ sigmaComparison Ψ K : (∐ X) ⟶ Ψ.obj (∐ K)) =
      adj.homEquiv _ _ (inv (sigmaComparison Λ X)) ≫
        Ψ.map (Limits.Sigma.map fun n ↦ (adj.homEquiv (X n) (K n)).symm (β n)) := by
  have hι (n : ℕ) : Limits.Sigma.ι X n ≫ adj.homEquiv _ _ (inv (sigmaComparison Λ X)) =
      adj.homEquiv _ _ (Limits.Sigma.ι (fun m ↦ Λ.obj (X m)) n) := by
    rw [← Adjunction.homEquiv_naturality_left, ← ι_comp_sigmaComparison Λ X n, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  refine Limits.Sigma.hom_ext _ _ fun n ↦ ?_
  rw [← Category.assoc, Limits.Sigma.ι_map, Category.assoc, ι_comp_sigmaComparison,
    ← Category.assoc, hι n, ← Adjunction.homEquiv_naturality_right, Limits.Sigma.ι_map,
    Adjunction.homEquiv_naturality_right, (adj.homEquiv _ _).apply_symm_apply]

/-- Let `Λ ⊣ Ψ` be an adjunction such that `Ψ` preserves zero morphisms and countable coproducts and
reflects zero objects. Let `E` be a family of objects such that every nonzero object has a nonzero
morphism from some `E i`, and every morphism from `E i` to a countable coproduct factors through a
coproduct of morphisms from objects of the family. Then the family `Λ(E i)` has the same two
properties. -/
theorem exists_generating_family_of_adjunction {Λ : B ⥤ A} {Ψ : A ⥤ B} (adj : Λ ⊣ Ψ)
    [Ψ.PreservesZeroMorphisms] [PreservesColimitsOfShape (Discrete ℕ) Ψ]
    [PreservesColimitsOfShape (Discrete ℕ) Λ]
    (hcons : ∀ K : A, IsZero (Ψ.obj K) → IsZero K)
    {ι : Type w} (E : ι → B)
    (hE : ∀ L : B, ¬ IsZero L → ∃ (i : ι) (f : E i ⟶ L), f ≠ 0)
    (hE' : ∀ (L : ℕ → B) (i : ι) (α : E i ⟶ ∐ L),
      ∃ (j : ℕ → ι) (β : ∀ n, E (j n) ⟶ L n) (γ : E i ⟶ ∐ fun n ↦ E (j n)),
        α = γ ≫ Limits.Sigma.map β) :
    (∀ K : A, ¬ IsZero K → ∃ (i : ι) (f : Λ.obj (E i) ⟶ K), f ≠ 0) ∧
      ∀ (K : ℕ → A) (i : ι) (α : Λ.obj (E i) ⟶ ∐ K),
        ∃ (j : ℕ → ι) (β : ∀ n, Λ.obj (E (j n)) ⟶ K n)
          (γ : Λ.obj (E i) ⟶ ∐ fun n ↦ Λ.obj (E (j n))),
          α = γ ≫ Limits.Sigma.map β := by
  constructor
  · intro K hK
    obtain ⟨i, f, hf⟩ := hE (Ψ.obj K) fun hz ↦ hK (hcons K hz)
    refine ⟨i, (adj.homEquiv _ _).symm f, fun h0 ↦ hf ?_⟩
    rw [← (adj.homEquiv _ _).apply_symm_apply f, h0, Adjunction.homEquiv_unit, Functor.map_zero,
      Limits.comp_zero]
  · intro K i α
    have hΨ : IsIso (sigmaComparison Ψ K) :=
      isIso_sigmaComparison_of_preservesColimit Ψ K inferInstance
    obtain ⟨j, β', γ', hfac⟩ :=
      hE' (fun n ↦ Ψ.obj (K n)) i (adj.homEquiv _ _ α ≫ inv (sigmaComparison Ψ K))
    have hΛ : IsIso (sigmaComparison Λ fun n ↦ E (j n)) :=
      isIso_sigmaComparison_of_preservesColimit Λ _ inferInstance
    refine ⟨j, fun n ↦ (adj.homEquiv _ _).symm (β' n),
      Λ.map γ' ≫ inv (sigmaComparison Λ fun n ↦ E (j n)), (adj.homEquiv _ _).injective ?_⟩
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left, Category.assoc,
      ← map_comp_sigmaComparison, ← Category.assoc, ← hfac, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]

/-- An equivalence of categories maps a family with the two properties of
`exists_generating_family_of_adjunction` to such a family. -/
theorem exists_generating_family_of_equivalence (e : B ≌ A)
    [e.functor.PreservesZeroMorphisms] [e.inverse.PreservesZeroMorphisms]
    {ι : Type w} (E : ι → B)
    (hE : ∀ L : B, ¬ IsZero L → ∃ (i : ι) (f : E i ⟶ L), f ≠ 0)
    (hE' : ∀ (L : ℕ → B) (i : ι) (α : E i ⟶ ∐ L),
      ∃ (j : ℕ → ι) (β : ∀ n, E (j n) ⟶ L n) (γ : E i ⟶ ∐ fun n ↦ E (j n)),
        α = γ ≫ Limits.Sigma.map β) :
    (∀ K : A, ¬ IsZero K → ∃ (i : ι) (f : e.functor.obj (E i) ⟶ K), f ≠ 0) ∧
      ∀ (K : ℕ → A) (i : ι) (α : e.functor.obj (E i) ⟶ ∐ K),
        ∃ (j : ℕ → ι) (β : ∀ n, e.functor.obj (E (j n)) ⟶ K n)
          (γ : e.functor.obj (E i) ⟶ ∐ fun n ↦ e.functor.obj (E (j n))),
          α = γ ≫ Limits.Sigma.map β :=
  exists_generating_family_of_adjunction e.toAdjunction
    (fun K hz ↦ by
      rw [IsZero.iff_id_eq_zero] at hz ⊢
      refine e.inverse.map_injective ?_
      rw [e.inverse.map_id, hz, Functor.map_zero])
    E hE hE'

end CategoryTheory

end
