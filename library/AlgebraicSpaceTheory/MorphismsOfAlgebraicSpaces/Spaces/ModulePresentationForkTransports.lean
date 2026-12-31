/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePresentationForkTransports.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Transport of a limiting fork

In an abelian category, a limiting fork of `t` and `s` gives a short exact sequence to the left with
second arrow `t - s`. A functor that preserves the limit maps a limiting fork to a limiting fork,
also up to isomorphisms of the two objects.

## References

* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

/-! ### Limiting forks and exactness -/

namespace CategoryTheory.ShortComplex

universe v u

/-- Let `e : A ⟶ M` be a limiting fork of `t, s : M ⟶ N` in an abelian category. Then `e` is a
monomorphism and `A ⟶ M ⟶ N` with second arrow `t - s` is exact. -/
theorem exact_and_mono_of_isLimit_fork {C : Type u} [Category.{v} C] [Abelian C] {A M N : C}
    (e : A ⟶ M) (t s : M ⟶ N) (hzero : e ≫ (t - s) = 0)
    (h : Nonempty (IsLimit (Fork.ofι e
      (show e ≫ t = e ≫ s by
        simpa only [Preadditive.comp_sub, sub_eq_zero] using hzero)))) :
    (ShortComplex.mk e (t - s) hzero).Exact ∧ Mono e :=
  (ShortComplex.exact_and_mono_f_iff_f_is_kernel _).2
    ⟨Preadditive.isLimitKernelForkOfFork h.some⟩

end CategoryTheory.ShortComplex

/-! ### Limiting forks and functors -/

namespace CategoryTheory.Limits

universe v v₂ u u₂

/-- Let `P : C ⥤ D` preserve the limit of `t₀, s₀ : M ⟶ N` and let `e₀` be a limiting fork of them.
A fork in `D` that corresponds to the image of `e₀` under isomorphisms `P.obj M ≅ M'` and `P.obj N ≅
N'` is a limit. -/
noncomputable def isLimitForkOfMap {C : Type u} {D : Type u₂} [Category.{v} C]
    [Category.{v₂} D] (P : C ⥤ D) {A M N : C} {e₀ : A ⟶ M} {t₀ s₀ : M ⟶ N}
    (h₀ : e₀ ≫ t₀ = e₀ ≫ s₀) [PreservesLimit (parallelPair t₀ s₀) P]
    (hl : IsLimit (Fork.ofι e₀ h₀)) {M' N' : D} (γ : P.obj M ≅ M') (δ : P.obj N ≅ N')
    {e : P.obj A ⟶ M'} {t s : M' ⟶ N'} (he : e = P.map e₀ ≫ γ.hom)
    (ht : γ.hom ≫ t = P.map t₀ ≫ δ.hom) (hs : γ.hom ≫ s = P.map s₀ ≫ δ.hom)
    (h : e ≫ t = e ≫ s) :
    IsLimit (Fork.ofι e h) := by
  subst he
  have hmap := (isLimitMapConeForkEquiv P h₀) (isLimitOfPreserves P hl)
  have ht' : γ.inv ≫ P.map t₀ ≫ δ.hom = t := by rw [← ht, Iso.inv_hom_id_assoc]
  have hs' : γ.inv ≫ P.map s₀ ≫ δ.hom = s := by rw [← hs, Iso.inv_hom_id_assoc]
  have key : ∀ c : Fork t s, (c.ι ≫ γ.inv) ≫ P.map t₀ = (c.ι ≫ γ.inv) ≫ P.map s₀ := fun c ↦
    (cancel_mono δ.hom).mp (by simpa only [Category.assoc, ht', hs'] using c.condition)
  refine Fork.IsLimit.mk _ (fun c ↦ (Fork.IsLimit.lift' hmap (c.ι ≫ γ.inv) (key c)).1) ?_ ?_
  · intro c
    have h1 := (Fork.IsLimit.lift' hmap (c.ι ≫ γ.inv) (key c)).2
    simp only [Fork.ι_ofι] at h1 ⊢
    rw [← Category.assoc, h1]
    simp
  · intro c m hm
    refine Fork.IsLimit.hom_ext hmap ?_
    rw [(Fork.IsLimit.lift' hmap (c.ι ≫ γ.inv) (key c)).2]
    simp only [Fork.ι_ofι] at hm ⊢
    rw [← hm]
    simp

end CategoryTheory.Limits

end
