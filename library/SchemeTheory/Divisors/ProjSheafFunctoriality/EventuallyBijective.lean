/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjSheafFunctoriality/EventuallyBijective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import SchemeTheory.CohomologyOfSchemes.ProjSerreCorrespondence.TorsionVanishing
public import SchemeTheory.ConstructionsOfSchemes.ProjMapData.Basic

/-!
# Graded maps that are bijective in large degrees

Let `φ : M → N` be a degree-preserving linear map of graded modules over a nonnegatively graded ring
`S`. If `φ` is bijective in all large degrees, then it is bijective on the localizations at every
point of `Proj S`: a power of a homogeneous element of positive degree outside the prime moves every
element into large degrees.

## Main results

* `ProjSheafFunctoriality.decompose_apply_eq`
*
  `ProjSheafFunctoriality.bijective_localizedModule_map_of_eventually_bijective`

## References

* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite DirectSum
open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.GradedLocalization
open DCAG.AlgebraicGeometry.ProjSerreCorrespondence (exists_homogeneous_pos_degree_notMem)

namespace DCAG.AlgebraicGeometry.ProjSheafFunctoriality

universe u v w

attribute [local instance] ProjectiveSpectrum.isPrime

variable {S : Type u} {M N : Type v} {σ : Type w}
  [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]
  {τ : Type*} [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [Decomposition 𝒨]
  [SetLike.GradedSMul 𝒮 𝒨]
  {υ : Type*} [SetLike υ N] [AddSubgroupClass υ N] (𝒩 : ℤ → υ) [Decomposition 𝒩]
  [SetLike.GradedSMul 𝒮 𝒩]

/-- A degree-preserving linear map commutes with the projections to the homogeneous components. -/
theorem decompose_apply_eq (φ : M →ₗ[S] N) (hφ : ∀ i (m : M), m ∈ 𝒨 i → φ m ∈ 𝒩 i)
    (w : M) (i : ℤ) :
    (DirectSum.decompose 𝒩 (φ w) i : N) = φ (DirectSum.decompose 𝒨 w i : M) := by
  induction w using DirectSum.Decomposition.inductionOn 𝒨 with
  | zero => simp
  | homogeneous m =>
      rename_i j
      rcases eq_or_ne i j with hij | hij
      · subst hij
        rw [DirectSum.decompose_of_mem_same 𝒨 m.2,
          DirectSum.decompose_of_mem_same 𝒩 (hφ i m m.2)]
      · rw [DirectSum.decompose_of_mem_ne 𝒨 m.2 (Ne.symm hij),
          DirectSum.decompose_of_mem_ne 𝒩 (hφ j m m.2) (Ne.symm hij), map_zero]
  | add m m' hm hm' =>
      simp only [map_add, DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add, hm,
        hm']

/-- A fraction is zero if and only if an element of the submonoid annihilates its numerator. -/
private theorem mk_eq_zero_iff {P : Type*} [AddCommGroup P] [Module S P]
    (T : Submonoid S) (n : P) (s : T) :
    (LocalizedModule.mk n s : LocalizedModule T P) = 0 ↔ ∃ u : T, u • n = 0 := by
  rw [show (0 : LocalizedModule T P) = LocalizedModule.mk 0 1 from
    (LocalizedModule.zero_mk 1).symm, LocalizedModule.mk_eq]
  simp

/-- Fractions with the same denominator are added in the numerator. -/
private theorem mk_add_mk_same {P : Type*} [AddCommGroup P] [Module S P]
    (T : Submonoid S) (s : T) (n n' : P) :
    (LocalizedModule.mk n s : LocalizedModule T P) + LocalizedModule.mk n' s =
      LocalizedModule.mk (n + n') s := by
  rw [LocalizedModule.mk_add_mk, ← smul_add, LocalizedModule.mk_cancel_common_left]

/-- If `(N₀ - i).toNat ≤ k` and `d` is positive, then `N₀ ≤ k * d + i`. -/
private theorem le_mul_add_of_toNat_le {N₀ i : ℤ} {d k : ℕ} (hd : 0 < d)
    (hk : (N₀ - i).toNat ≤ k) : N₀ ≤ (k : ℤ) * d + i := by
  have hd1 : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have h0 : (0 : ℤ) ≤ ((N₀ - i).toNat : ℤ) := by positivity
  have h1 : N₀ - i ≤ ((N₀ - i).toNat : ℤ) := Int.self_le_toNat _
  have h2 : ((N₀ - i).toNat : ℤ) ≤ k := by exact_mod_cast hk
  nlinarith

omit [AddSubgroupClass τ M] [Decomposition 𝒨] in
/-- Multiplication by the `k`-th power of an element of degree `d` raises degrees by `k * d`. -/
private theorem pow_smul_mem_graded {g : S} {d : ℕ} (hg : g ∈ 𝒮 d) (k : ℕ) {i : ℤ} {m : M}
    (hm : m ∈ 𝒨 i) : g ^ k • m ∈ 𝒨 ((k : ℤ) * d + i) :=
  SetLike.GradedSMul.smul_mem (A := 𝒮) (B := 𝒨) (SetLike.pow_mem_graded k hg) hm

omit [SetLike.GradedSMul 𝒮 𝒩] in
/-- Let `φ` be injective in all degrees `≥ N₀` and let `g` have positive degree. Some power of `g`
annihilates each element of the kernel of `φ`. -/
private theorem exists_pow_smul_eq_zero
    (φ : M →ₗ[S] N) (hφ : ∀ i (m : M), m ∈ 𝒨 i → φ m ∈ 𝒩 i) {N₀ : ℤ}
    (hinj : ∀ j : ℤ, N₀ ≤ j → ∀ m : M, m ∈ 𝒨 j → φ m = 0 → m = 0)
    {g : S} {d : ℕ} (hd : 0 < d) (hg : g ∈ 𝒮 d) {w : M} (hw : φ w = 0) :
    ∃ k : ℕ, g ^ k • w = 0 := by
  classical
  refine ⟨(DirectSum.decompose 𝒨 w).support.sup fun i ↦ (N₀ - i).toNat, ?_⟩
  rw [← DirectSum.sum_support_decompose 𝒨 w, Finset.smul_sum,
    DirectSum.sum_support_decompose 𝒨 w]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi0 : φ (DirectSum.decompose 𝒨 w i : M) = 0 := by
    rw [← decompose_apply_eq (𝒨 := 𝒨) (𝒩 := 𝒩) φ hφ, hw, DirectSum.decompose_zero,
      DirectSum.zero_apply, ZeroMemClass.coe_zero]
  exact hinj _ (le_mul_add_of_toNat_le hd (Finset.le_sup (f := fun i ↦ (N₀ - i).toNat) hi)) _
    (pow_smul_mem_graded 𝒮 𝒨 hg _ (DirectSum.decompose 𝒨 w i).2)
    (by rw [map_smul, hi0, smul_zero])

omit [SetLike.GradedSMul 𝒮 𝒩] in
/-- If `φ` is injective in all degrees `≥ N₀`, then it is injective on the localizations at every
point of `Proj S`. -/
private theorem injective_localizedModule_map_of_eventually_injective
    (φ : M →ₗ[S] N) (hφ : ∀ i (m : M), m ∈ 𝒨 i → φ m ∈ 𝒩 i) {N₀ : ℤ}
    (hinj : ∀ j : ℤ, N₀ ≤ j → ∀ m : M, m ∈ 𝒨 j → φ m = 0 → m = 0)
    (x : ProjectiveSpectrum.top 𝒮) :
    Function.Injective
      (LocalizedModule.map x.asHomogeneousIdeal.toIdeal.primeCompl φ :
        ModuleFiber (M := M) 𝒮 x → ModuleFiber (M := N) 𝒮 x) := by
  classical
  set T := x.asHomogeneousIdeal.toIdeal.primeCompl
  obtain ⟨d, hd, g, hg, hgx⟩ := exists_homogeneous_pos_degree_notMem 𝒮 x
  have hkerzero : ∀ w : LocalizedModule T M, LocalizedModule.map T φ w = 0 → w = 0 := by
    intro w
    induction w using LocalizedModule.induction_on with
    | h m s =>
      intro hw0
      rw [LocalizedModule.map_mk] at hw0
      obtain ⟨u, hu⟩ := (mk_eq_zero_iff T (φ m) s).mp hw0
      rw [Submonoid.smul_def, ← map_smul] at hu
      obtain ⟨k, hzero⟩ := exists_pow_smul_eq_zero 𝒮 𝒨 𝒩 φ hφ hinj hd hg hu
      refine (mk_eq_zero_iff T m s).mpr ⟨⟨g ^ k, T.pow_mem hgx k⟩ * u, ?_⟩
      change (g ^ k * (u : S)) • m = 0
      rw [mul_smul]
      exact hzero
  intro a b hab
  have hsub : LocalizedModule.map T φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
  exact sub_eq_zero.mp (hkerzero _ hsub)

omit [AddSubgroupClass τ M] [Decomposition 𝒨] [SetLike.GradedSMul 𝒮 𝒨] in
/-- If `φ` is surjective in all degrees `≥ N₀`, then it is surjective on the localizations at every
point of `Proj S`. -/
private theorem surjective_localizedModule_map_of_eventually_surjective
    (φ : M →ₗ[S] N) {N₀ : ℤ}
    (hsurj : ∀ j : ℤ, N₀ ≤ j → ∀ n : N, n ∈ 𝒩 j → ∃ m : M, m ∈ 𝒨 j ∧ φ m = n)
    (x : ProjectiveSpectrum.top 𝒮) :
    Function.Surjective
      (LocalizedModule.map x.asHomogeneousIdeal.toIdeal.primeCompl φ :
        ModuleFiber (M := M) 𝒮 x → ModuleFiber (M := N) 𝒮 x) := by
  classical
  set T := x.asHomogeneousIdeal.toIdeal.primeCompl
  obtain ⟨d, hd, g, hg, hgx⟩ := exists_homogeneous_pos_degree_notMem 𝒮 x
  intro z
  induction z using LocalizedModule.induction_on with
  | h n s =>
    suffices h : ∃ w : LocalizedModule T M,
        LocalizedModule.map T φ w = LocalizedModule.mk n s by
      obtain ⟨w, hw⟩ := h
      exact ⟨w, hw⟩
    induction n using DirectSum.Decomposition.inductionOn 𝒩 with
    | zero => exact ⟨0, by simp⟩
    | homogeneous n =>
        rename_i j
        set k := (N₀ - j).toNat
        obtain ⟨m, -, hφm⟩ := hsurj _ (le_mul_add_of_toNat_le (i := j) hd le_rfl) _
          (pow_smul_mem_graded 𝒮 𝒩 hg k n.2)
        refine ⟨LocalizedModule.mk m (⟨g ^ k, T.pow_mem hgx k⟩ * s), ?_⟩
        rw [LocalizedModule.map_mk, hφm]
        exact LocalizedModule.mk_cancel_common_left ⟨g ^ k, T.pow_mem hgx k⟩ s (n : N)
    | add n n' hn hn' =>
        obtain ⟨w, hw⟩ := hn
        obtain ⟨w', hw'⟩ := hn'
        exact ⟨w + w', by rw [map_add, hw, hw', mk_add_mk_same]⟩

/-- If `φ` is bijective in all degrees `≥ N₀`, then it is bijective on the localizations at every
point of `Proj S`. -/
theorem bijective_localizedModule_map_of_eventually_bijective
    (φ : M →ₗ[S] N) (hφ : ∀ i (m : M), m ∈ 𝒨 i → φ m ∈ 𝒩 i) {N₀ : ℤ}
    (hinj : ∀ j : ℤ, N₀ ≤ j → ∀ m : M, m ∈ 𝒨 j → φ m = 0 → m = 0)
    (hsurj : ∀ j : ℤ, N₀ ≤ j → ∀ n : N, n ∈ 𝒩 j → ∃ m : M, m ∈ 𝒨 j ∧ φ m = n)
    (x : ProjectiveSpectrum.top 𝒮) :
    Function.Bijective
      (LocalizedModule.map x.asHomogeneousIdeal.toIdeal.primeCompl φ :
        ModuleFiber (M := M) 𝒮 x → ModuleFiber (M := N) 𝒮 x) :=
  ⟨injective_localizedModule_map_of_eventually_injective 𝒮 𝒨 𝒩 φ hφ hinj x,
    surjective_localizedModule_map_of_eventually_surjective 𝒮 𝒨 𝒩 φ hsurj x⟩

end DCAG.AlgebraicGeometry.ProjSheafFunctoriality

end
