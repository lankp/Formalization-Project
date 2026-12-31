/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/ModuleSheaf/Degreewise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Order.AddTorsor
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Nakayama
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.LiftPresentation
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.AwayLocalization
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.AwayRing

/-!
# Maps of graded modules that are a localization in every degree

A semilinear map `f : M → N` of graded modules over a graded ring map `φ : 𝒜 → ℬ` is a
degreewise localization at an element `g` of degree zero if `𝒩 i` is the localization of `ℳ i` at
`g` for every `i`.  Then `N` is the localization of `M` at `g`.

## Main definitions

* `DCAG.GradedLocalization.IsAwayDegreewiseModule`: the hypothesis on `f`.

## Main results

* `DCAG.GradedLocalization.IsAwayDegreewiseModule.exists_pow_smul_eq_map`: every element of `N` is,
  up to a power of `φ g`, in the image of `f`.
* `DCAG.GradedLocalization.IsAwayDegreewiseModule.exists_pow_smul_eq_zero`: every element of the
  kernel of `f` is annihilated by a power of `g`.
* `DCAG.GradedLocalization.IsAwayDegreewiseModule.exists_common_pow_smul_eq_map`: one power of `φ g`
  lifts a numerator and a denominator.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
-/

@[expose] public section

universe u

namespace DCAG.GradedLocalization

variable {A B M N : Type u} {σ τ μ ν : Type*}
  [CommRing A] [CommRing B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  [SetLike μ M] [AddSubgroupClass μ M] [SetLike ν N] [AddSubgroupClass ν N]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  {ℳ : ℤ → μ} {𝒩 : ℤ → ν} [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
  {φ : 𝒜 →+*ᵍ ℬ} {f : M →ₛₗ[φ.toRingHom] N} {g : A}

/-- A semilinear map of graded modules that preserves degrees and is, in each degree, the
localization at an element `g` of degree zero. -/
structure IsAwayDegreewiseModule (φ : 𝒜 →+*ᵍ ℬ) (ℳ : ℤ → μ) (𝒩 : ℤ → ν)
    (f : M →ₛₗ[φ.toRingHom] N) (g : A) : Prop where
  /-- `f` preserves degrees. -/
  map_mem (i : ℤ) {m : M} (hm : m ∈ ℳ i) : f m ∈ 𝒩 i
  /-- Every homogeneous element of `𝒩` is the image of a homogeneous element of `ℳ` of the same
  degree after multiplication by a power of the image of `g`. -/
  surj (i : ℤ) (y : N) (hy : y ∈ 𝒩 i) : ∃ (k : ℕ) (x : M), x ∈ ℳ i ∧ f x = φ g ^ k • y
  /-- A homogeneous element of the kernel is annihilated by a power of `g`. -/
  torsion (i : ℤ) (x : M) (hx : x ∈ ℳ i) (h : f x = 0) : ∃ k : ℕ, g ^ k • x = 0

namespace IsAwayDegreewiseModule

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- A `φ`-semilinear map sends `gʲ • x` to `(φ g)ʲ • f x`. -/
private theorem map_pow_smul (f : M →ₛₗ[φ.toRingHom] N) (j : ℕ) (x : M) :
    f (g ^ j • x) = φ g ^ j • f x := by
  simp only [map_smulₛₗ, map_pow, GradedRingHom.coe_toRingHom]

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- The map `f` commutes with taking homogeneous components. -/
theorem map_decompose (hm : IsAwayDegreewiseModule φ ℳ 𝒩 f g) (x : M) (i : ℤ) :
    f (DirectSum.decompose ℳ x i : M) = (DirectSum.decompose 𝒩 (f x) i : N) :=
  (DirectSum.coe_decompose_map (ℳ := ℳ) (𝒩 := 𝒩) f.toAddMonoidHom
    (fun j _ hj ↦ hm.map_mem j hj) i x).symm

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ]
  [AddSubgroupClass μ M] [DirectSum.Decomposition ℳ] in
/-- Every element of `N` is, up to a power of `φ g`, the image of an element of `M`. -/
theorem exists_pow_smul_eq_map (hm : IsAwayDegreewiseModule φ ℳ 𝒩 f g) (y : N) :
    ∃ (k : ℕ) (x : M), f x = φ g ^ k • y := by
  classical
  choose k x _ hxy using fun i ↦ hm.surj i _ (DirectSum.decompose 𝒩 y i).2
  refine ⟨(DirectSum.decompose 𝒩 y).support.sup k,
    ∑ i ∈ (DirectSum.decompose 𝒩 y).support,
      g ^ ((DirectSum.decompose 𝒩 y).support.sup k - k i) • x i, ?_⟩
  calc f (∑ i ∈ (DirectSum.decompose 𝒩 y).support,
          g ^ ((DirectSum.decompose 𝒩 y).support.sup k - k i) • x i)
      = ∑ i ∈ (DirectSum.decompose 𝒩 y).support,
          φ g ^ (DirectSum.decompose 𝒩 y).support.sup k •
            ((DirectSum.decompose 𝒩 y i : 𝒩 i) : N) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_pow_smul, hxy i, smul_smul, ← pow_add,
          Nat.sub_add_cancel (Finset.le_sup (f := k) hi)]
    _ = φ g ^ (DirectSum.decompose 𝒩 y).support.sup k • y := by
        rw [← Finset.smul_sum, DirectSum.sum_support_decompose]

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- Every element of the kernel of `f` is annihilated by a power of `g`. -/
theorem exists_pow_smul_eq_zero (hm : IsAwayDegreewiseModule φ ℳ 𝒩 f g) {x : M}
    (hx : f x = 0) : ∃ k : ℕ, g ^ k • x = 0 := by
  classical
  choose k hk using fun i ↦ hm.torsion i _ (DirectSum.decompose ℳ x i).2
    (by rw [hm.map_decompose x i, hx]; simp)
  refine ⟨(DirectSum.decompose ℳ x).support.sup k, ?_⟩
  have hsplit : g ^ (DirectSum.decompose ℳ x).support.sup k • x =
      ∑ i ∈ (DirectSum.decompose ℳ x).support,
        g ^ (DirectSum.decompose ℳ x).support.sup k •
          ((DirectSum.decompose ℳ x i : ℳ i) : M) := by
    rw [← Finset.smul_sum, DirectSum.sum_support_decompose]
  rw [hsplit]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [← Nat.sub_add_cancel (Finset.le_sup (f := k) hi), pow_add, mul_smul, hk i, smul_zero]

omit [AddSubgroupClass τ B] [GradedRing ℬ] [AddSubgroupClass μ M] [AddSubgroupClass ν N]
  [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] in
/-- For homogeneous `m` in `N` and `s` in `B` there is one power of `φ g` whose products with `m`
and `s` are images of homogeneous elements of the same degrees. -/
theorem exists_common_pow_smul_eq_map (h : IsAwayDegreewise φ g)
    (hm : IsAwayDegreewiseModule φ ℳ 𝒩 f g) (hg : g ∈ 𝒜 0)
    (hsmul : ∀ (j : ℕ) {x : M} {i : ℤ}, x ∈ ℳ i → g ^ j • x ∈ ℳ i)
    {d : ℤ} {e : ℕ} {m : N} {s : B} (hmd : m ∈ 𝒩 d) (hs : s ∈ ℬ e) :
    ∃ (m' : M) (s' : A) (i : ℕ), m' ∈ ℳ d ∧ s' ∈ 𝒜 e ∧
      f m' = φ g ^ i • m ∧ φ s' = φ g ^ i * s := by
  obtain ⟨i₁, m₁, hm₁, hm₁eq⟩ := hm.surj d m hmd
  obtain ⟨i₂, s₁, hs₁, hs₁eq⟩ := h.surj e s hs
  have hgpow : g ^ (max i₁ i₂ - i₂) ∈ 𝒜 0 := by
    simpa using SetLike.pow_mem_graded (max i₁ i₂ - i₂) hg
  refine ⟨g ^ (max i₁ i₂ - i₁) • m₁, s₁ * g ^ (max i₁ i₂ - i₂), max i₁ i₂,
    hsmul _ hm₁, by simpa using SetLike.mul_mem_graded hs₁ hgpow, ?_, ?_⟩
  · rw [map_pow_smul, hm₁eq, smul_smul, ← pow_add, Nat.sub_add_cancel (le_max_left i₁ i₂)]
  · rw [map_mul, map_pow, hs₁eq, mul_right_comm, ← pow_add,
      Nat.add_sub_cancel' (le_max_right i₁ i₂)]

end IsAwayDegreewiseModule

end DCAG.GradedLocalization
