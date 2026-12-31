/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjStalkGlobalSections/EventuallyBijectiveStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjMapData.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.Stalk
public import SchemeTheory.Divisors.ProjSheafFunctoriality.EventuallyBijective

/-!
# Maps of graded modules bijective in large degrees are bijective on stalks

Let `S` be a nonnegatively graded ring and `φ : M →ₗ[S] N` a degree-preserving map of `ℤ`-graded
modules which is bijective in all degrees `≥ N₀`. The induced map `M₍p₎ → N₍p₎` is bijective for
every point `p` of `Proj S`.

## Main results

* `bijOn_degreeZeroModuleAt_of_eventually_bijective`: if `φ` is bijective in all degrees `≥ N₀`, the
  map of localizations at a point of `Proj S` restricts to a bijection between the degree-zero
  parts.

## References

* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite DirectSum
open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.GradedLocalization
open DCAG.AlgebraicGeometry.ProjSerreCorrespondence (exists_homogeneous_pos_degree_notMem)
open DCAG.AlgebraicGeometry.ProjSheafFunctoriality
  (bijective_localizedModule_map_of_eventually_bijective)

namespace DCAG.AlgebraicGeometry.ProjStalkGlobalSections

universe u v w

attribute [local instance] ProjectiveSpectrum.isPrime

variable {S : Type u} {M N : Type v} {σ : Type w}
  [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]
  {τ : Type*} [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [Decomposition 𝒨]
  [SetLike.GradedSMul 𝒮 𝒨]
  {υ : Type*} [SetLike υ N] [AddSubgroupClass υ N] (𝒩 : ℤ → υ) [Decomposition 𝒩]
  [SetLike.GradedSMul 𝒮 𝒩]

/-- If `φ` is bijective in all degrees `≥ N₀`, the map of localizations at a point of `Proj S`
restricts to a bijection between the degree-zero parts. -/
theorem bijOn_degreeZeroModuleAt_of_eventually_bijective
    (φ : M →ₗ[S] N) (hφ : ∀ i (m : M), m ∈ 𝒨 i → φ m ∈ 𝒩 i) {N₀ : ℤ}
    (hinj : ∀ j : ℤ, N₀ ≤ j → ∀ m : M, m ∈ 𝒨 j → φ m = 0 → m = 0)
    (hsurj : ∀ j : ℤ, N₀ ≤ j → ∀ n : N, n ∈ 𝒩 j → ∃ m : M, m ∈ 𝒨 j ∧ φ m = n)
    (x : ProjectiveSpectrum.top 𝒮) :
    letI : Module (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
        (ModuleFiber (M := M) 𝒮 x) :=
      Module.compHom _ (algebraMap
        (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
        (Localization x.asHomogeneousIdeal.toIdeal.primeCompl))
    letI : Module (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
        (ModuleFiber (M := N) 𝒮 x) :=
      Module.compHom _ (algebraMap
        (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
        (Localization x.asHomogeneousIdeal.toIdeal.primeCompl))
    Set.BijOn (LocalizedModule.map x.asHomogeneousIdeal.toIdeal.primeCompl φ)
      (degreeZeroModuleAt 𝒮 𝒨 x) (degreeZeroModuleAt 𝒮 𝒩 x) := by
  set T := x.asHomogeneousIdeal.toIdeal.primeCompl with hT
  have hbij := bijective_localizedModule_map_of_eventually_bijective 𝒮 𝒨 𝒩 φ hφ hinj hsurj x
  refine ⟨fun a ha ↦ ?_, fun a _ b _ hab ↦ hbij.1 hab, fun z hz ↦ ?_⟩
  · obtain ⟨d, m, s, hm, hs, rfl⟩ := exists_mk_of_mem_degreeZeroModuleAt 𝒮 𝒨 x ha
    rw [LocalizedModule.map_mk]
    exact mk_mem_degreeZeroModuleAt 𝒮 𝒩 x d (φ m) s (hφ d m hm) hs
  · obtain ⟨d, n, s, hn, hs, rfl⟩ := exists_mk_of_mem_degreeZeroModuleAt 𝒮 𝒩 x hz
    obtain ⟨e, he_pos, t, ht, htx⟩ := exists_homogeneous_pos_degree_notMem 𝒮 x
    -- a power `tᵏ` moves `n` into a degree in which `φ` is surjective
    let k := (N₀ - (d : ℤ)).toNat
    have hge : N₀ ≤ ((k * e + d : ℕ) : ℤ) := by
      have hk : k ≤ k * e := Nat.le_mul_of_pos_right k he_pos
      lia
    have htk : t ^ k ∈ 𝒮 (k * e) := by simpa using SetLike.pow_mem_graded k ht
    obtain ⟨m, hm, hφm⟩ := hsurj _ hge _ (smul_mem_graded_nat 𝒮 𝒩 htk hn)
    let q : T := ⟨t ^ k, T.pow_mem htx k⟩
    refine ⟨LocalizedModule.mk m (q * s),
      mk_mem_degreeZeroModuleAt 𝒮 𝒨 x _ m _ hm (SetLike.mul_mem_graded htk hs), ?_⟩
    rw [LocalizedModule.map_mk, hφm]
    exact LocalizedModule.mk_cancel_common_left q s n

end DCAG.AlgebraicGeometry.ProjStalkGlobalSections

end
