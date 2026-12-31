/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.Depth.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Depth of modules, and endomorphisms with a power in the ring

Let `T` be a module over a commutative ring `A`.  The depth of a module `N` with respect to `T` is
at least `d` if $\mathrm{Ext}^i_A(T, N) = 0$ for `i < d`.  This file has three bounds for it: for a
direct summand, for a finite product, and for a module with an injective endomorphism, a power of
which is multiplication by an element of `A` that kills `T`.

## Main results

* `ModuleCat.depth_le_of_retraction`: a direct summand of `N` has at least the depth of `N`.
* `ModuleCat.le_depth_pi`: the depth of a finite product.
* `ModuleCat.le_depth_of_exact`: the depth of a kernel.
* `ModuleCat.le_depth_of_pow_eq_smul`: the depth of `N` and of the cokernel of an endomorphism.

## Tags

depth, Ext
-/

public section

open CategoryTheory Abelian

universe v u

namespace ModuleCat

variable {A : Type u} [CommRing A] [Small.{v} A] (T : ModuleCat.{v} A) {N N' N'' : Type v}
  [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N'] [AddCommGroup N''] [Module A N'']

/-- The depth is at least `d` if and only if $\operatorname{Ext}^i(T,M)=0$ for all $i<d$. -/
theorem le_depth_iff {M : ModuleCat.{v} A} {d : ℕ} :
    d ≤ T.depth M ↔ ∀ i < d, Subsingleton (Ext T M i) :=
  ⟨fun h _ hi ↦ subsingleton_ext_of_lt_depth (lt_of_lt_of_le (Nat.cast_lt.2 hi) h),
    fun h ↦ le_sSup fun i hi ↦ h i (Nat.cast_lt.1 hi)⟩

/-- A direct summand of a module has at least the depth of the module. -/
theorem depth_le_of_retraction (i : N →ₗ[A] N') (p : N' →ₗ[A] N) (h : p ∘ₗ i = .id) :
    T.depth (of A N') ≤ T.depth (of A N) := by
  refine ENat.forall_natCast_le_iff_le.1 fun d hd ↦ (le_depth_iff T).2 fun j hj ↦ ?_
  have := (le_depth_iff T).1 hd j hj
  refine ⟨fun x y ↦ ?_⟩
  have hx (x : Ext T (of A N) j) : x = (x.comp (Ext.mk₀ (ofHom i)) (add_zero j)).comp
      (Ext.mk₀ (ofHom p)) (add_zero j) := by
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← ofHom_comp, h]
    exact (Ext.comp_mk₀_id x).symm
  rw [hx x, hx y, Subsingleton.elim (x.comp (Ext.mk₀ (ofHom i)) (add_zero j))]

/-- The depth of a finite product is at least `d` if this holds for the factors. -/
theorem le_depth_pi {ι : Type} [Finite ι] {M : ι → Type v} [∀ j, AddCommGroup (M j)]
    [∀ j, Module A (M j)] {d : ℕ} (h : ∀ j, d ≤ T.depth (of A (M j))) :
    d ≤ T.depth (of A (∀ j, M j)) := by
  classical
  cases nonempty_fintype ι
  refine (le_depth_iff T).2 fun i hi ↦ ⟨fun x y ↦ ?_⟩
  have hx (x : Ext T (of A (∀ j, M j)) i) : x = 0 := by
    have h1 : 𝟙 (of A (∀ j, M j)) =
        ∑ j, ofHom (LinearMap.proj j) ≫ ofHom (LinearMap.single A M j) := by
      ext v
      simp [hom_sum]
    rw [← Ext.comp_mk₀_id x, h1, Ext.mk₀_sum, Ext.comp_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have := (le_depth_iff T).1 (h j) i hi
    rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
      Subsingleton.elim (x.comp (Ext.mk₀ _) _) 0, Ext.zero_comp]
  rw [hx x, hx y]

omit [Small.{v} A] in
/-- An exact sequence of modules as a short exact sequence in the category. -/
private theorem shortExact_of_exact {f : N' →ₗ[A] N} {g : N →ₗ[A] N''} (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    (ShortComplex.moduleCatMk f g hfg.linearMap_comp_eq_zero).ShortExact :=
  .mk' ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 hfg)
    ((mono_iff_injective _).2 hf) ((epi_iff_surjective _).2 hg)

/-- The depth of a kernel is at least `d` if the depth of the module is at least `d` and that of the
quotient at least `d - 1`. -/
theorem le_depth_of_exact {f : N' →ₗ[A] N} {g : N →ₗ[A] N''} (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) {d : ℕ} (h : d ≤ T.depth (of A N))
    (h' : d ≤ T.depth (of A N'') + 1) : d ≤ T.depth (of A N') :=
  have h0 := depth_min_snd_trd_add_one_le_fst_right T
    (.moduleCatMk f g hfg.linearMap_comp_eq_zero) (shortExact_of_exact hf hfg hg)
  (le_inf h h').trans h0

/-- Let `φ` be an injective endomorphism of `N` with cokernel `N''`.  If a power of `φ` is
multiplication by an element of `A` that kills `T`, then the depth of `N` is at least that of `N''`
plus one. -/
theorem le_depth_of_pow_eq_smul {φ : N →ₗ[A] N} {g : N →ₗ[A] N''} (hφ : Function.Injective φ)
    (hφg : Function.Exact φ g) (hg : Function.Surjective g) {n : ℕ} {a : A}
    (hn : φ ^ n = a • LinearMap.id) (ha : ∀ x : T, a • x = 0) {d : ℕ}
    (h : d ≤ T.depth (of A N'') + 1) : d ≤ T.depth (of A N) := by
  have hS := shortExact_of_exact hφ hφg hg
  have : Mono (ofHom φ) := (mono_iff_injective _).2 hφ
  refine (le_depth_iff T).2 fun i hi ↦ ?_
  have h1 (x : Ext T (of A N) i) (hx : x.comp (Ext.mk₀ (ofHom φ)) (add_zero i) = 0) : x = 0 := by
    cases i with
    | zero => exact Ext.postcomp_mk₀_injective_of_mono T (ofHom φ) (by simpa using hx)
    | succ i =>
      obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ T hS x hx rfl
      have h3 : (i : ℕ∞) + 1 < T.depth (of A N'') + 1 := lt_of_lt_of_le (mod_cast hi) h
      have : Subsingleton (Ext T (ShortComplex.moduleCatMk φ g hφg.linearMap_comp_eq_zero).X₃ i) :=
        subsingleton_ext_of_lt_depth (lt_of_add_lt_add_right h3)
      exact congr(($(Subsingleton.elim y 0)).comp hS.extClass rfl).trans (Ext.zero_comp ..)
  have h2 (m : ℕ) (x : Ext T (of A N) i)
      (hx : x.comp (Ext.mk₀ (ofHom (φ ^ m))) (add_zero i) = 0) : x = 0 := by
    induction m generalizing x with
    | zero => exact (Ext.comp_mk₀_id x).symm.trans hx
    | succ m ih =>
      refine h1 x (ih _ ?_)
      rwa [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← ofHom_comp,
        ← Module.End.mul_eq_comp, ← pow_succ]
  refine ⟨fun x y ↦ ?_⟩
  have h3 (x : Ext T (of A N) i) : x = 0 := by
    refine h2 n x ?_
    have h4 : ofHom (φ ^ n) = a • 𝟙 (of A N) := by rw [hn]; rfl
    have h5 : a • 𝟙 T = 0 := by ext x; exact ha x
    rw [h4, ← Ext.smul_eq_comp_mk₀, ← Ext.mk₀_id_comp (a • x), Ext.comp_smul, ← Ext.smul_comp,
      ← Ext.mk₀_smul, h5, Ext.mk₀_zero, Ext.zero_comp]
  rw [h3 x, h3 y]

end ModuleCat
