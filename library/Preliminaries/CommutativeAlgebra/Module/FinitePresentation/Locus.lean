/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Module/FinitePresentation/Locus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init

/-!
# The open locus where a map of modules is an isomorphism

## Main results

* `LinearMap.isOpen_setOf_localizedMap_atPrime_bijective`: let `φ : M → N` be a map from a finite to
  a finitely presented module. The set of primes `p` such that `φ_p` is bijective is open in
  `Spec R`.

## References

* [Stacks Project, Tag 05GF](https://stacks.math.columbia.edu/tag/05GF)
-/

@[expose] public section

namespace DCAG.FinitePresentation.BijectiveLocus

/-- For submonoids `S ≤ T` the localization at `T` of `φ_S : M_S → N_S` is `φ_T`. -/
private lemma map_liftOfLE_map {R : Type*} [CommSemiring R] {M N : Type*} [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] {S T : Submonoid R} (hST : S ≤ T)
    (φ : M →ₗ[R] N) :
    IsLocalizedModule.map T (LocalizedModule.liftOfLE S T hST (M := M))
        (LocalizedModule.liftOfLE S T hST (M := N))
        (IsLocalizedModule.map S (LocalizedModule.mkLinearMap S M)
          (LocalizedModule.mkLinearMap S N) φ)
      = IsLocalizedModule.map T (LocalizedModule.mkLinearMap T M)
        (LocalizedModule.mkLinearMap T N) φ := by
  refine IsLocalizedModule.linearMap_ext T (LocalizedModule.mkLinearMap T M)
    (LocalizedModule.mkLinearMap T N) (LinearMap.ext fun x ↦ ?_)
  conv_lhs => rw [LinearMap.comp_apply,
    show LocalizedModule.mkLinearMap T M x
      = LocalizedModule.liftOfLE S T hST (LocalizedModule.mkLinearMap S M x) from
      (IsLocalizedModule.liftOfLE_apply ..).symm]
  rw [IsLocalizedModule.map_apply, IsLocalizedModule.map_apply, LinearMap.comp_apply,
    IsLocalizedModule.map_apply, IsLocalizedModule.liftOfLE_apply]

/-- If the localization of `φ` at a submonoid `S` is bijective, so is its localization at every
larger submonoid. -/
private lemma map_bijective_of_le {R : Type*} [CommSemiring R] {M N : Type*} [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] {S T : Submonoid R} (hST : S ≤ T)
    (φ : M →ₗ[R] N) (h : Function.Bijective (LocalizedModule.map S φ)) :
    Function.Bijective (LocalizedModule.map T φ) := by
  have hφ : Function.Bijective (IsLocalizedModule.map S (LocalizedModule.mkLinearMap S M)
      (LocalizedModule.mkLinearMap S N) φ) :=
    (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective _ _).mpr h
  refine (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective
    (LocalizedModule.mkLinearMap T M) (LocalizedModule.mkLinearMap T N)).mp ?_
  rw [← map_liftOfLE_map hST φ]
  exact ⟨IsLocalizedModule.map_injective T _ _ _ hφ.1,
    IsLocalizedModule.map_surjective T _ _ _ hφ.2⟩

/-- **Stacks 05GF.** Let `φ : M → N` be a map from a finite to a finitely presented module. The set
of primes `p` such that `φ_p : M_p → N_p` is bijective is open in `Spec R`. -/
@[stacks 05GF]
theorem _root_.LinearMap.isOpen_setOf_localizedMap_atPrime_bijective
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) [Module.Finite R M] [Module.FinitePresentation R N] :
    IsOpen {p : PrimeSpectrum R |
      Function.Bijective (LocalizedModule.map p.asIdeal.primeCompl φ)} := by
  refine isOpen_iff_forall_mem_open.mpr fun p hp ↦ ?_
  obtain ⟨g, hg, hbij⟩ := Module.FinitePresentation.exists_notMem_bijective φ p.asIdeal
    (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M)
    (LocalizedModule.mkLinearMap p.asIdeal.primeCompl N)
    ((IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective _ _).mpr hp)
  exact ⟨PrimeSpectrum.basicOpen g, fun q hq ↦ map_bijective_of_le
    (Submonoid.powers_le.mpr ((PrimeSpectrum.mem_basicOpen g q).mp hq)) φ hbij,
    (PrimeSpectrum.basicOpen g).2, (PrimeSpectrum.mem_basicOpen g p).mpr hg⟩

end DCAG.FinitePresentation.BijectiveLocus
