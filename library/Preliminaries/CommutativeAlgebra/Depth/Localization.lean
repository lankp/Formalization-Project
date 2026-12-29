/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Depth/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Mathlib.Tactic.ReduceModChar
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Std.Tactic.BVDecide.Normalize.Prop

public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Functoriality
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.MoreOnAlgebra.Equidimensional.FlatLocal

/-!
# Depth and localization

Let `(R, 𝔪)` be a Noetherian local ring.

## Main results

* `Module.depth_le_depth_localized_add_ringKrullDim_quotient`: `depth(M) ≤ depth(M_𝔭) + dim(R ⧸ 𝔭)`
  for a finite `R`-module `M` and a prime `𝔭`.

## References

* [Stacks Project, Tag 090R](https://stacks.math.columbia.edu/tag/090R)
* [Stacks Project, Tag 0BK4](https://stacks.math.columbia.edu/tag/0BK4)
* [Stacks Project, Tag 0FCC](https://stacks.math.columbia.edu/tag/0FCC)
-/

@[expose] public section

@[expose] public section

namespace DCAG.Depth.LocalizedInfimum

open Ideal IsLocalRing Module Pointwise RingTheory.Sequence

universe u v w x y

section Depth

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
  (I : Ideal R)

/-- Dividing by a nonzerodivisor in `I` drops the `I`-depth by exactly one (Stacks 090R), so
`n + 1 ≤ depth_I(M)` gives `n ≤ depth_I(M/xM)`. -/
private theorem le_depth_quotSMulTop [IsNoetherianRing R] {x : R} (hx : x ∈ I)
    (hreg : IsSMulRegular M x) {n : ℕ} (h : ((n + 1 : ℕ) : ℕ∞) ≤ depth R I M) :
    (n : ℕ∞) ≤ depth R I (QuotSMulTop x M) := by
  rw [← (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append I M).1 x hx hreg] at h
  push_cast at h
  exact (WithTop.add_le_add_iff_right (z := (1 : ℕ∞)) ENat.one_ne_top).mp h

end Depth

/-- **Localizing at `𝔭` costs nothing.** The image in `R_𝔭` of a weakly `M`-regular sequence with
all terms in `𝔭` is a weakly `M_𝔭`-regular sequence of the same length with all terms in the
maximal ideal of `R_𝔭`, so its length is at most `depth_{𝔭R_𝔭}(M_𝔭)`. -/
private theorem length_le_depth_localized_of_isWeaklyRegular {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] (p : Ideal R) [p.IsPrime]
    (Rₚ : Type*) [CommRing Rₚ] [Algebra R Rₚ] [IsLocalization.AtPrime Rₚ p] [IsLocalRing Rₚ]
    {Mₚ : Type*} [AddCommGroup Mₚ] [Module R Mₚ] [Module Rₚ Mₚ] [IsScalarTower R Rₚ Mₚ]
    (f : M →ₗ[R] Mₚ) [IsLocalizedModule p.primeCompl f] {rs : List R}
    (hmem : ∀ r ∈ rs, r ∈ p) (hreg : IsWeaklyRegular M rs) :
    (rs.length : ℕ∞) ≤ depth Rₚ (maximalIdeal Rₚ) Mₚ := by
  have : Module.Finite Rₚ Mₚ := Module.Finite.of_isLocalizedModule p.primeCompl f
  have hmemₚ : ∀ r ∈ rs.map (algebraMap R Rₚ), r ∈ maximalIdeal Rₚ := by
    rintro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Rₚ p a).mpr (hmem a ha)
  simpa using DCAG.Depth.ModNonzerodivisor.length_le_depth_of_isWeaklyRegular (maximalIdeal Rₚ)
    hmemₚ (hreg.of_isLocalizedModule Rₚ p.primeCompl f)

end DCAG.Depth.LocalizedInfimum

end

@[expose] public section

namespace DCAG.Depth.LocalizedCoheightBound

-- The `universe` command above is scoped to a section that has already been closed.
universe u v

open Ideal IsLocalRing Module Order RingTheory.Sequence

section

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **Prime avoidance for the associated primes.** An ideal contained in no associated prime of a
finite module over a Noetherian ring contains a nonzerodivisor on that module. -/
private theorem exists_mem_isSMulRegular_of_forall_not_le [IsNoetherianRing R] [Module.Finite R M]
    {I : Ideal R} (h : ∀ q ∈ associatedPrimes R M, ¬ I ≤ q) : ∃ x ∈ I, IsSMulRegular M x := by
  have hns : ¬ ((I : Set R) ⊆ ⋃ q ∈ associatedPrimes R M, (q : Set R)) := fun hsub => by
    obtain ⟨q, hq, hle⟩ := (I.subset_union_prime_finite (associatedPrimes.finite R M) (f := id)
      0 0 fun _ hq _ _ ↦ hq.isPrime).1 (by simpa only [id] using hsub)
    exact h q hq hle
  rw [biUnion_associatedPrimes_eq_compl_regular] at hns
  obtain ⟨x, hxI, hx⟩ := Set.not_subset.mp hns
  exact ⟨x, hxI, by simpa using hx⟩

/-- **Stacks 0BK4 in coheights, at a smaller prime.** If an associated prime of `M` contains a
prime `𝔭`, then `depth_𝔪(M) ≤ coheight 𝔭`: the associated prime bounds the depth by the
dimension of its own quotient, and a larger prime has a smaller coheight. -/
private theorem depth_le_coheight_of_le_of_mem_associatedPrimes [IsNoetherianRing R]
    [IsLocalRing R] [Module.Finite R M] (p : Ideal R) [hp : p.IsPrime] {q : Ideal R}
    (hq : q ∈ associatedPrimes R M) (hpq : p ≤ q) :
    depth R (maximalIdeal R) M ≤ coheight (⟨p, hp⟩ : PrimeSpectrum R) := by
  have hqp : q.IsPrime := hq.isPrime
  have h : (depth R (maximalIdeal R) M : WithBot ℕ∞) ≤
      (coheight (⟨q, hqp⟩ : PrimeSpectrum R) : WithBot ℕ∞) := by
    rw [coheight_eq_ringKrullDim_quotient ⟨q, hqp⟩]
    exact Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes hq
  exact (WithBot.coe_le_coe.mp h).trans
    (coheight_anti ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hpq))

end

/-- **The induction of Stacks 0FCC, over a fixed ring.** If `n ≤ depth_𝔪(M)`, then there is a
weakly `M`-regular sequence with all terms in `𝔭` whose length `r` satisfies
`n ≤ r + coheight 𝔭`. The module varies along the induction, `M` being replaced by `M/xM`, so it
is quantified over inside, while the ring stays fixed. -/
private theorem exists_isWeaklyRegular_length_add_coheight {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (p : Ideal R) [hp : p.IsPrime] (n : ℕ) :
    ∀ (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M],
      (n : ℕ∞) ≤ depth R (maximalIdeal R) M →
      ∃ rs : List R, (∀ r ∈ rs, r ∈ p) ∧ IsWeaklyRegular M rs ∧
        (n : ℕ∞) ≤ (rs.length : ℕ∞) + coheight (⟨p, hp⟩ : PrimeSpectrum R) := by
  induction n with
  | zero =>
    intro M _ _ _ _
    exact ⟨[], by simp, IsWeaklyRegular.nil R M, by simp⟩
  | succ n ih =>
    intro M _ _ _ hd
    by_cases hle : ((n + 1 : ℕ) : ℕ∞) ≤ coheight (⟨p, hp⟩ : PrimeSpectrum R)
    · exact ⟨[], by simp, IsWeaklyRegular.nil R M, by simpa using hle⟩
    · -- `𝔭` is contained in no associated prime of `M`, so it contains a nonzerodivisor.
      obtain ⟨x, hxp, hxreg⟩ := exists_mem_isSMulRegular_of_forall_not_le (I := p)
        fun q hq hpq => hle (hd.trans (depth_le_coheight_of_le_of_mem_associatedPrimes p hq hpq))
      obtain ⟨rs, hmem, hreg, hlen⟩ := ih (QuotSMulTop x M)
        (DCAG.Depth.LocalizedInfimum.le_depth_quotSMulTop _ (le_maximalIdeal hp.ne_top hxp) hxreg
          hd)
      refine ⟨x :: rs, List.forall_mem_cons.mpr ⟨hxp, hmem⟩,
        (isWeaklyRegular_cons_iff M x rs).mpr ⟨hxreg, hreg⟩, ?_⟩
      calc ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by push_cast; ring
        _ ≤ ((rs.length : ℕ∞) + coheight (⟨p, hp⟩ : PrimeSpectrum R)) + 1 := by gcongr
        _ = ((x :: rs).length : ℕ∞) + coheight (⟨p, hp⟩ : PrimeSpectrum R) := by
            push_cast [List.length_cons]; ring

/-- **Depth drops by at most `dim(R/𝔭)` under localization.** Let `(R, 𝔪)` be a Noetherian
local ring, `M` a finite `R`-module and `𝔭 ⊆ R` a prime ideal. Then
`depth_𝔪(M) ≤ depth_{𝔭R_𝔭}(M_𝔭) + dim(R/𝔭)`. The localization is presented abstractly: `Rₚ`
is any localization of `R` at `𝔭` and `f : M →ₗ[R] Mₚ` any localization of `M` at `𝔭`. The
inequality is read in `WithBot ℕ∞`, where `ringKrullDim` lives. -/
@[stacks 0FCC "Stated in `WithBot ℕ∞` with the smaller side on the left, for `Module.depth`
(Tag 00LI) along the maximal ideals of `R` and of `Rₚ`, and with the localizations presented by
`IsLocalization.AtPrime` and `IsLocalizedModule`."]
public theorem _root_.Module.depth_le_depth_localized_add_ringKrullDim_quotient {R : Type*}
    [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (p : Ideal R) [p.IsPrime] (Rₚ : Type*) [CommRing Rₚ] [Algebra R Rₚ]
    [IsLocalization.AtPrime Rₚ p] [IsLocalRing Rₚ] (Mₚ : Type*) [AddCommGroup Mₚ]
    [Module R Mₚ] [Module Rₚ Mₚ] [IsScalarTower R Rₚ Mₚ] (f : M →ₗ[R] Mₚ)
    [IsLocalizedModule p.primeCompl f] :
    (depth R (IsLocalRing.maximalIdeal R) M : WithBot ℕ∞) ≤
      (depth Rₚ (IsLocalRing.maximalIdeal Rₚ) Mₚ : WithBot ℕ∞) + ringKrullDim (R ⧸ p) := by
  rw [← coheight_eq_ringKrullDim_quotient ⟨p, inferInstance⟩, ← WithBot.coe_add, WithBot.coe_le_coe,
    ← ENat.forall_natCast_le_iff_le]
  intro n hn
  obtain ⟨rs, hmem, hreg, hlen⟩ := exists_isWeaklyRegular_length_add_coheight p n M hn
  exact hlen.trans (add_le_add
    (DCAG.Depth.LocalizedInfimum.length_le_depth_localized_of_isWeaklyRegular p Rₚ f hmem hreg)
    le_rfl)

end DCAG.Depth.LocalizedCoheightBound

end

@[expose] public section

namespace Module

end Module

end
