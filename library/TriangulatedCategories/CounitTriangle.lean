/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# The exact sequence of a distinguished triangle on a counit

Let `L ⊣ G` be an adjunction with `L : D ⥤ C` and `C` pretriangulated, and let `T` be a
distinguished triangle whose second morphism is the counit `L (G M) ⟶ M`, up to an isomorphism
`T.obj₂ ≅ L (G M)`.  Then for every `N` the sequence
`Hom(T.obj₁⟦1⟧, N) → Hom(M, N) → Hom(G M, G N)`, given by precomposition with the third morphism
and by the functor `G`, is exact.

## Main results

* `CategoryTheory.Pretriangulated.exact_comp_mor₃_map_of_counit`.
-/

public section

open CategoryTheory Category Limits

namespace CategoryTheory.Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasZeroMorphisms D]
  {L : D ⥤ C} {G : C ⥤ D} [G.PreservesZeroMorphisms]

/-- For a distinguished triangle on the counit `L (G M) ⟶ M` of an adjunction `L ⊣ G`, the
sequence `Hom(T.obj₁⟦1⟧, N) → Hom(M, N) → Hom(G M, G N)` is exact. -/
lemma exact_comp_mor₃_map_of_counit (adj : L ⊣ G) (T : Triangle C) (hT : T ∈ distTriang C)
    (e : T.obj₂ ≅ L.obj (G.obj T.obj₃)) (he : e.hom ≫ adj.counit.app T.obj₃ = T.mor₂) (N : C) :
    Function.Exact (fun v : T.obj₁⟦(1 : ℤ)⟧ ⟶ N ↦ T.mor₃ ≫ v)
      (fun u : T.obj₃ ⟶ N ↦ G.map u) := by
  have key : ∀ u : T.obj₃ ⟶ N, G.map u = 0 ↔ T.mor₂ ≫ u = 0 := by
    intro u
    have h : adj.homEquiv _ _ (adj.counit.app T.obj₃ ≫ u) = G.map u := by
      rw [Adjunction.homEquiv_unit, G.map_comp, adj.right_triangle_components_assoc]
    have h₀ : adj.homEquiv (G.obj T.obj₃) N 0 = 0 := by
      rw [Adjunction.homEquiv_unit, G.map_zero, comp_zero]
    rw [← h, ← h₀, (adj.homEquiv _ _).apply_eq_iff_eq, ← he, assoc]
    exact ⟨fun h' ↦ by rw [h', comp_zero], fun h' ↦ by
      rw [← cancel_epi e.hom, h', comp_zero]⟩
  intro u
  rw [key]
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := Triangle.yoneda_exact₃ T hT u hu
    exact ⟨v, hv.symm⟩
  · rintro ⟨v, rfl⟩
    rw [← assoc, comp_distTriang_mor_zero₂₃ _ hT, zero_comp]

end CategoryTheory.Pretriangulated
