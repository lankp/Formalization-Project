/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import Preliminaries.CommutativeAlgebra.Depth.Dimension
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.ENatToNat

public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.Topology.Dimension.Krull
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
public import Preliminaries.SetTheory.HeightCoheight
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Localization of Cohen–Macaulay modules

## Main results

* `Module.depth_eq_supportDim_of_isLocalizedModule`: the localizations of a finite Cohen–Macaulay
  module over a Noetherian local ring are Cohen–Macaulay.
* `Module.IsMaximalCohenMacaulay.of_isLocalization_atPrime`: the localizations of a Noetherian local
  Cohen–Macaulay ring are Cohen–Macaulay.

## References

* [Stacks Project, Tag 00NB](https://stacks.math.columbia.edu/tag/00NB)
* [Stacks Project, Tag 0AAG](https://stacks.math.columbia.edu/tag/0AAG)
* [Stacks Project, Tag 0FCC](https://stacks.math.columbia.edu/tag/0FCC)
-/

@[expose] public section

namespace DCAG.CohenMacaulay.ModuleLocalization

/-- Over a Noetherian local ring, the summand `dim(R/𝔭)` cancels from both sides of an inequality in
`WithBot ℕ∞`. -/
private lemma le_of_add_ringKrullDim_quotient_le {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (p : Ideal R) [p.IsPrime] {a b : WithBot ℕ∞}
    (h : a + ringKrullDim (R ⧸ p) ≤ b + ringKrullDim (R ⧸ p)) : a ≤ b := by
  lift ringKrullDim (R ⧸ p) to ℕ∞ using
    (by rw [ne_eq, ringKrullDim_eq_bot_iff_subsingleton]; exact not_subsingleton _) with d hd
  lift d to ℕ using by
    simpa [← hd] using ne_top_of_le_ne_top ringKrullDim_ne_top (ringKrullDim_quotient_le p)
  exact ENat.WithBot.add_le_add_natCast_right_iff.mp h

section Localization

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {Rₚ : Type*} [CommRing Rₚ] [Algebra R Rₚ] {Mₚ : Type*} [AddCommGroup Mₚ] [Module R Mₚ]
  [Module Rₚ Mₚ] [IsScalarTower R Rₚ Mₚ]

/-- A localization of `M` has no larger support over `R` than `M` itself. -/
private lemma support_subset_of_isLocalizedModule (S : Submonoid R) (f : M →ₗ[R] Mₚ)
    [IsLocalizedModule S f] : Module.support R Mₚ ⊆ Module.support R M := fun q hq ↦ by
  by_contra h
  rw [Module.notMem_support_iff'] at h
  refine absurd hq (Module.notMem_support_iff'.mpr fun y ↦ ?_)
  obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S f y
  obtain ⟨r, hr, hrm⟩ := h m
  exact ⟨r, hr, by rw [Function.uncurry_apply_pair, ← IsLocalizedModule.mk'_smul, hrm,
    IsLocalizedModule.mk'_zero]⟩

variable (p : Ideal R) [hp : p.IsPrime]
  (hsupp : (⟨p, hp⟩ : PrimeSpectrum R) ∈ Module.support R M)

/-- The dimension of `Supp(M_𝔭)` is at most the height of `𝔭` in `Supp(M)`. -/
private lemma supportDim_le_height [IsLocalization.AtPrime Rₚ p] (f : M →ₗ[R] Mₚ)
    [IsLocalizedModule p.primeCompl f] :
    Module.supportDim Rₚ Mₚ ≤
      (Order.height (⟨⟨p, hp⟩, hsupp⟩ : Module.support R M) : WithBot ℕ∞) := by
  have hmem : ∀ q : Module.support Rₚ Mₚ,
      PrimeSpectrum.comap (algebraMap R Rₚ) q.1 ∈ Module.support R M := fun q ↦
    support_subset_of_isLocalizedModule p.primeCompl f
      (Module.support_subset_preimage_comap (A := Rₚ) q.2)
  have hle : ∀ q : PrimeSpectrum Rₚ,
      PrimeSpectrum.comap (algebraMap R Rₚ) q ≤ (⟨p, hp⟩ : PrimeSpectrum R) := fun q ↦
    (IsLocalization.AtPrime.primeSpectrumOrderIso Rₚ p q).2
  rw [Module.supportDim, Order.height_eq_krullDim_Iic]
  exact Order.krullDim_le_of_strictMono (fun q ↦ ⟨⟨_, hmem q⟩, hle q.1⟩)
    fun _ _ hab ↦ (IsLocalization.AtPrime.primeSpectrumOrderIso Rₚ p).strictMono hab

/-- The dimension of `R/𝔭` is at most the coheight of `𝔭` in `Supp(M)`. -/
private lemma ringKrullDim_quotient_le_coheight :
    ringKrullDim (R ⧸ p) ≤
      (Order.coheight (⟨⟨p, hp⟩, hsupp⟩ : Module.support R M) : WithBot ℕ∞) := by
  have hIci : PrimeSpectrum.zeroLocus (R := R) (p : Set R) =
    Set.Ici (⟨p, hp⟩ : PrimeSpectrum R) := rfl
  rw [ringKrullDim_quotient, hIci, Order.coheight_eq_krullDim_Ici]
  exact Order.krullDim_le_of_strictMono
    (fun q ↦ ⟨⟨q.1, Module.mem_support_mono q.2 hsupp⟩, q.2⟩) fun _ _ hab ↦ hab

include hsupp in
/-- If `𝔭 ∈ Supp(M)`, then `dim Supp(M_𝔭) + dim(R/𝔭) ≤ dim Supp(M)`. -/
@[ega "0 16.5.10" "partial"]
private lemma supportDim_add_ringKrullDim_quotient_le_supportDim [IsLocalization.AtPrime Rₚ p]
    (f : M →ₗ[R] Mₚ) [IsLocalizedModule p.primeCompl f] :
    Module.supportDim Rₚ Mₚ + ringKrullDim (R ⧸ p) ≤ Module.supportDim R M :=
  (add_le_add (supportDim_le_height p hsupp f) (ringKrullDim_quotient_le_coheight p hsupp)).trans
    (Order.height_add_coheight_le_krullDim _)

end Localization

/-- **Stacks 0AAG.** Let `M` be a finite Cohen–Macaulay module over a Noetherian local ring `R`, and
let `𝔭` be a prime in the support of `M`. Then `M_𝔭` is a Cohen–Macaulay `R_𝔭`-module. -/
@[stacks 0AAG,
  ega "0 16.5.10",
  ega "0 16.5.13" "forward direction"]
theorem _root_.Module.depth_eq_supportDim_of_isLocalizedModule {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M]
    (hM : (Module.depth R (IsLocalRing.maximalIdeal R) M : WithBot ℕ∞) = Module.supportDim R M)
    (p : Ideal R) [p.IsPrime] (Rₚ : Type*) [CommRing Rₚ] [Algebra R Rₚ]
    [IsLocalization.AtPrime Rₚ p] [IsLocalRing Rₚ] (Mₚ : Type*) [AddCommGroup Mₚ] [Nontrivial Mₚ]
    [Module R Mₚ] [Module Rₚ Mₚ] [IsScalarTower R Rₚ Mₚ] (f : M →ₗ[R] Mₚ)
    [IsLocalizedModule p.primeCompl f] :
    (Module.depth Rₚ (IsLocalRing.maximalIdeal Rₚ) Mₚ : WithBot ℕ∞) = Module.supportDim Rₚ Mₚ := by
  have hfin : Module.Finite Rₚ Mₚ := Module.Finite.of_isLocalizedModule p.primeCompl f
  -- `𝔭` lies in the support of `M`, because `M_𝔭` is nonzero.
  have hsupp : (⟨p, ‹p.IsPrime›⟩ : PrimeSpectrum R) ∈ Module.support R M :=
    Module.mem_support_iff.mpr (IsLocalizedModule.iso p.primeCompl f).toEquiv.nontrivial
  refine le_antisymm (Module.depth_le_supportDim Rₚ (IsLocalRing.maximalIdeal Rₚ) Mₚ
    (Module.maximalIdeal_smul_top_ne_top Mₚ)) ?_
  -- Stacks 0FCC and the drop of the support dimension, after cancelling `dim (R ⧸ 𝔭)`.
  exact le_of_add_ringKrullDim_quotient_le p
    ((supportDim_add_ringKrullDim_quotient_le_supportDim p hsupp f).trans (hM.symm.trans_le
      (Module.depth_le_depth_localized_add_ringKrullDim_quotient M p Rₚ Mₚ f)))

end DCAG.CohenMacaulay.ModuleLocalization

namespace DCAG.CohenMacaulay.LocalizationAtPrime

/-- **Stacks 00NB.** If `R` is a Noetherian local Cohen–Macaulay ring, then `R_𝔭` is Cohen–Macaulay
for every prime `𝔭` of `R`. -/
@[stacks 00NB,
  ega "0 16.5.10" "(i) for M = A",
  ega "0 16.5.13" "partial",
  ega "IV 6.11.5" "special case"]
theorem _root_.Module.IsMaximalCohenMacaulay.of_isLocalization_atPrime {R : Type*}
    [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hR : Module.IsMaximalCohenMacaulay R R) (p : Ideal R)
    [p.IsPrime] (Rₚ : Type*) [CommRing Rₚ] [Algebra R Rₚ] [IsLocalization.AtPrime Rₚ p]
    [IsLocalRing Rₚ] : Module.IsMaximalCohenMacaulay Rₚ Rₚ := by
  have hR' : (Module.depth R (IsLocalRing.maximalIdeal R) R : WithBot ℕ∞) = ringKrullDim R := hR
  have hM : (Module.depth R (IsLocalRing.maximalIdeal R) R : WithBot ℕ∞) = Module.supportDim R R :=
    hR'.trans (Module.supportDim_self_eq_ringKrullDim R).symm
  change (Module.depth Rₚ (IsLocalRing.maximalIdeal Rₚ) Rₚ : WithBot ℕ∞) = ringKrullDim Rₚ
  exact (Module.depth_eq_supportDim_of_isLocalizedModule R hM p Rₚ Rₚ
    (Algebra.linearMap R Rₚ)).trans (Module.supportDim_self_eq_ringKrullDim Rₚ)

end DCAG.CohenMacaulay.LocalizationAtPrime
