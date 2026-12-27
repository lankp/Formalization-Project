/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.TruncationCorrection
import StacksFrontier.Algebra.Homology.DerivedCategory.TriangleMorphismHomology

/-!
# Morphisms to an object placed in the top degree

Let `E` be an object of `D^{≤ n}` of a derived category.  A morphism `E ⟶ N'[-n]` that is an
isomorphism on `Hⁿ` is universal among the morphisms from `E` to objects placed in degree `n`, and a
morphism of `D^{≤ n}` that is an epimorphism on `Hⁿ` can be cancelled in front of a morphism to
`D^{≥ n}`.

## Main results

* `DerivedCategory.eq_zero_of_epi_homologyMap`: the cancellation.
* `DerivedCategory.exists_comp_singleFunctor_map_eq`: the factorization.

## References

* [Stacks Project, Tag 06XS](https://stacks.math.columbia.edu/tag/06XS)
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- Let `e : E ⟶ E'` be a morphism of `D^{≤ n}` that is an epimorphism on `Hⁿ`.  Then a morphism
from `E'` to an object of `D^{≥ n}` is zero if its composite with `e` is. -/
theorem eq_zero_of_epi_homologyMap {E E' Y : DerivedCategory C} (n : ℤ) [E.IsLE n] [E'.IsLE n]
    [Y.IsGE n] (e : E ⟶ E') [Epi ((homologyFunctor C n).map e)] (φ : E' ⟶ Y) (h : e ≫ φ = 0) :
    φ = 0 := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle e
  have hZ : Z.IsLE (n - 1) := by
    rw [isLE_iff]
    intro i hi
    refine isZero_homologyFunctor_obj₃ hT i ?_
      ⟨fun _ _ _ ↦ (E.isZero_of_isLE n (i + 1) (by lia)).eq_of_tgt _ _⟩
    obtain rfl | hi' := (show n ≤ i by lia).eq_or_lt
    · assumption
    · exact ⟨fun _ _ _ ↦ (E'.isZero_of_isLE n i hi').eq_of_src _ _⟩
  obtain ⟨ψ, rfl⟩ := Triangle.yoneda_exact₂ _ hT φ h
  exact (congrArg (g ≫ ·) (TStructure.t.zero_of_isLE_of_isGE ψ (n - 1) n (by lia) hZ ‹_›)).trans
    comp_zero

/-- Let `τ : E ⟶ N'[-n]` be a morphism from an object of `D^{≤ n}` that is an isomorphism on `Hⁿ`.
Then every morphism from `E` to an object `N` placed in degree `n` factors through `τ`. -/
theorem exists_comp_singleFunctor_map_eq {E : DerivedCategory C} (n : ℤ) [E.IsLE n] {N N' : C}
    (τ : E ⟶ (singleFunctor C n).obj N') (hτ : IsIso ((homologyFunctor C n).map τ))
    (f : E ⟶ (singleFunctor C n).obj N) : ∃ g : N' ⟶ N, τ ≫ (singleFunctor C n).map g = f := by
  obtain ⟨Z, u, δ, hT⟩ := distinguished_cocone_triangle τ
  have hZ : Z.IsLE (n - 2) := by
    have : (Triangle.mk τ u δ).obj₁.IsLE n := ‹_›
    have h : ((singleFunctor C n).obj N').IsLE n ∧ ((singleFunctor C n).obj N').IsGE n :=
      ⟨inferInstance, inferInstance⟩
    have : (Triangle.mk τ u δ).obj₂.IsLE n := h.1
    have : (Triangle.mk τ u δ).obj₂.IsGE n := h.2
    exact isLE_obj₃_of_isIso_homologyMap hT n hτ
  have hZ' : TStructure.t.IsLE (Z⟦(-1 : ℤ)⟧) (n - 1) :=
    TStructure.t.isLE_shift Z (n - 2) (-1) (n - 1) (by lia)
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) f
    (TStructure.t.zero_of_isLE_of_isGE _ (n - 1) n (by lia) hZ' inferInstance)
  obtain ⟨g', hg'⟩ := (singleFunctor C n).map_surjective (X := N') (Y := N) g
  exact ⟨g', (congrArg (τ ≫ ·) hg').trans hg.symm⟩

/-- Let `Y` lie in `D^{≤ 0}`, let `τ : Y ⟶ N[0]` be an isomorphism on `H⁰` and let `π : N ⟶ W` be an
epimorphism.  Suppose that `Y ⟶ N[0] ⟶ W[0]` factors as `t : Y ⟶ G` followed by `g`, and that
`c : X ≅ Y ⟶ A` factors through `Y ⟶ W[0]` by `k : W[0] ⟶ A`.  Then `c` factors as `t` followed by
`g ≫ k`, and `g ≫ k ≫ x` is zero for each morphism `x` from `A` to an object of `D^{≥ 0}` with
`c ≫ x = 0`. -/
theorem comp_eq_and_comp_eq_zero_of_epi {X Y G A : DerivedCategory C} [Y.IsLE 0] {N W : C}
    (τ : Y ⟶ (singleFunctor C 0).obj N) (hτ : IsIso ((homologyFunctor C 0).map τ)) (π : N ⟶ W)
    (hπ : Epi π) {t : Y ⟶ G} {g : G ⟶ (singleFunctor C 0).obj W}
    (hg : t ≫ g = τ ≫ (singleFunctor C 0).map π) (σ : X ≅ Y) {k : (singleFunctor C 0).obj W ⟶ A}
    {c : X ⟶ A} (hk : σ.hom ≫ τ ≫ (singleFunctor C 0).map π ≫ k = c) :
    (σ.hom ≫ t) ≫ g ≫ k = c ∧ ∀ E : DerivedCategory C, E.IsGE 0 →
      ∀ x : A ⟶ E, c ≫ x = 0 → (g ≫ k) ≫ x = 0 := by
  refine ⟨by rw [← hk, ← reassoc_of% hg, Category.assoc], fun E hE x hx ↦
    (Category.assoc _ _ _).trans ?_⟩
  have h₁ : Epi ((homologyFunctor C 0).map ((singleFunctor C 0).map π)) :=
    ((MorphismProperty.epimorphisms C).arrow_mk_iso_iff (Arrow.isoMk
      ((singleFunctorCompHomologyFunctorIso C 0).app N)
      ((singleFunctorCompHomologyFunctorIso C 0).app W)
      ((singleFunctorCompHomologyFunctorIso C 0).hom.naturality π).symm)).2 hπ
  have h₂ : Epi ((homologyFunctor C 0).map (τ ≫ (singleFunctor C 0).map π)) := by
    rw [Functor.map_comp]
    infer_instance
  rw [eq_zero_of_epi_homologyMap 0 (τ ≫ (singleFunctor C 0).map π) (k ≫ x), comp_zero]
  rw [← cancel_epi σ.hom, comp_zero, ← hx, ← hk]
  simp only [Category.assoc]

end DerivedCategory
