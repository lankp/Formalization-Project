/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/UniversallyInjectiveBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.Tags.StacksAttribute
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
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Composition
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Flat.RegularSequenceOverBase
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Noetherian.Spec

/-!
# Universal injectivity of a flat base change over a local base

Let `R → S` be a local homomorphism of local rings which is essentially of finite presentation,
let `N` be a finitely presented `S`-module which is flat over `R`, and let `S → S'` be a flat
ring map. Writing `Σ ⊆ S` for the set of elements acting injectively on the closed fibre
`N / 𝔪_R N`:

* the localization `Σ⁻¹S` is semilocal, its maximal ideals coming from the associated primes of
  the closed fibre;
* each element of `Σ` acts on `N` by a universally injective homothety, and `N → Σ⁻¹N` is
  universally injective over `R`;
* if the image of `Spec(S') → Spec(S)` contains every associated prime of the closed fibre, then
  `N → N ⊗[S] S'` is universally injective over `R`.

## Main results

* `DCAG.UniversalInjectivity.range_under_localization_nonZeroSMulDivisors`: its prime
  spectrum, described by contraction to `S`.
* `DCAG.UniversalInjectivity.universallyInjectivePoly_lsmul_of_nonZeroSMulDivisors`: the
  homotheties by elements regular on the closed fibre are universally injective over `R`.

## Implementation notes

The multiplicative subset of the source is Mathlib's `nonZeroSMulDivisors`, and the closed
fibre is the quotient of `N` by `Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) • ⊤`,
so that the closed-fibre module is a module over the closed-fibre ring. Associated primes are
the strict associated primes `IsAssociatedPrimeStacks`/`assStacks` of Stacks 00LA, where the
annihilator of an element is required to equal the prime exactly rather than up to radical.
Semilocality is finiteness of `MaximalSpectrum`.

Universal injectivity is the universe-polymorphic `UniversallyInjectivePoly`: the test module
ranges over an arbitrary universe, and the source and target of the map need not share one.

The hypothesis on the image of `Spec(S') → Spec(S)` is spelled out as the existence of a prime
of `S'` with the prescribed contraction, and the canonical base-change map `n ↦ n ⊗ 1` is
`(TensorProduct.mk S N S').flip 1`.

## References

* [Stacks Project, Tag 05DE](https://stacks.math.columbia.edu/tag/05DE)
* [Stacks Project, Tag 05DF](https://stacks.math.columbia.edu/tag/05DF)
* [Stacks Project, Tag 05DG](https://stacks.math.columbia.edu/tag/05DG)
-/

@[expose] public section

open IsLocalRing
open scoped TensorProduct

universe u v w x

namespace DCAG.UniversalInjectivity

/-! ### The localization at the elements regular on the closed fibre

In this section `I ⊆ A` is an ideal such that `M` is a module over `A ⧸ I`; in the applications
`I` cuts out the closed fibre. -/

section AssociatedPrimes

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- The colon ideal of `⊥` by a singleton is the torsion ideal of the element. -/
private lemma bot_colon_singleton_eq_torsionOf (m : M) :
    (⊥ : Submodule A M).colon ({m} : Set M) = Ideal.torsionOf A M m := by
  rw [Submodule.bot_colon', Ideal.annihilator_span_singleton_eq_torsionOf]

/-- The strict associated primes of Stacks 00LA are the associated primes of Stacks 05BY. -/
private lemma assStacks_eq_assPrimes : assStacks A M = DCAG.AssociatedPrimes.assPrimes A M := by
  ext p
  simp only [mem_assStacks_iff, DCAG.AssociatedPrimes.mem_assPrimes_iff]
  constructor
  · rintro ⟨hp, m, hm⟩
    have hm' : (⊥ : Submodule A M).colon ({m} : Set M) = p := by
      simpa [Submodule.colon_span] using hm
    exact ⟨hp, m, (bot_colon_singleton_eq_torsionOf m).symm.trans hm'⟩
  · rintro ⟨hp, m, hm⟩
    have hm' : (⊥ : Submodule A M).colon ({m} : Set M) = p :=
      (bot_colon_singleton_eq_torsionOf m).trans hm
    exact ⟨hp, m, by simpa [Submodule.colon_span] using hm'⟩

/-- Over a Noetherian ring the associated primes of Stacks 05BY are Mathlib's
`associatedPrimes`. -/
private lemma assPrimes_eq_associatedPrimes [IsNoetherianRing A] :
    DCAG.AssociatedPrimes.assPrimes A M = associatedPrimes A M := by
  ext p
  rw [DCAG.AssociatedPrimes.mem_assPrimes_iff, AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  constructor
  · rintro ⟨hp, m, hm⟩
    exact ⟨hp, m, hm.symm.trans (bot_colon_singleton_eq_torsionOf m).symm⟩
  · rintro ⟨hp, m, hm⟩
    exact ⟨hp, m, (bot_colon_singleton_eq_torsionOf m).symm.trans hm.symm⟩

/-- The primes of `A` that survive the localization at the regular elements are exactly the
primes disjoint from the regular elements. -/
private lemma range_under_localization {T : Type*} [CommRing T] [Algebra A T]
    [IsLocalization (nonZeroSMulDivisors A M) T] :
    Set.range (fun q : PrimeSpectrum T => q.asIdeal.under A) =
      {p : Ideal A | p.IsPrime ∧ Disjoint (nonZeroSMulDivisors A M : Set A) (p : Set A)} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    have h := (IsLocalization.isPrime_iff_isPrime_disjoint
      (nonZeroSMulDivisors A M) T q.asIdeal).mp q.isPrime
    exact ⟨h.1, h.2⟩
  · rintro ⟨hp, hdis⟩
    refine ⟨⟨Ideal.map (algebraMap A T) p,
      IsLocalization.isPrime_of_isPrime_disjoint (nonZeroSMulDivisors A M) T p hp hdis⟩, ?_⟩
    change (Ideal.map (algebraMap A T) p).under A = p
    exact IsLocalization.under_map_of_isPrime_disjoint (nonZeroSMulDivisors A M) T hp hdis

/-- For a module over `A ⧸ I`, the associated primes over `A` are the contractions of the
associated primes over `A ⧸ I`. -/
private lemma assStacks_quotient_comap (I : Ideal A) [Module (A ⧸ I) M]
    [IsScalarTower A (A ⧸ I) M] :
    assStacks A M =
      (fun p : Ideal (A ⧸ I) => p.comap (Ideal.Quotient.mk I)) '' assStacks (A ⧸ I) M := by
  rw [assStacks_eq_assPrimes (A := A), ← DCAG.AssociatedPrimes.image_comap_assPrimes_quotient
    (I := I),
    ← assStacks_eq_assPrimes (A := A ⧸ I)]

/-- An element of `A` acts regularly on a module over `A ⧸ I` exactly when its class does. -/
private lemma isSMulRegular_quotient_iff (I : Ideal A) [Module (A ⧸ I) M]
    [IsScalarTower A (A ⧸ I) M] (y : A) :
    IsSMulRegular M y ↔ IsSMulRegular M (Ideal.Quotient.mk I y) := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul, isSMulRegular_iff_right_eq_zero_of_smul]
  constructor <;> intro h m hm <;> apply h m
  · rwa [← IsScalarTower.algebraMap_smul (A ⧸ I) y m, Ideal.Quotient.algebraMap_eq]
  · rwa [← IsScalarTower.algebraMap_smul (A ⧸ I) y m, Ideal.Quotient.algebraMap_eq] at hm

variable (I : Ideal A) [Module (A ⧸ I) M] [IsScalarTower A (A ⧸ I) M] [IsNoetherianRing (A ⧸ I)]
  [Module.Finite (A ⧸ I) M]

include I

omit [Module A M] [IsScalarTower A (A ⧸ I) M] in
/-- A finite module over a Noetherian ring has finitely many associated primes. -/
private lemma assStacks_finite_of_quotient : (assStacks (A ⧸ I) M).Finite := by
  simpa only [assStacks_eq_assPrimes, assPrimes_eq_associatedPrimes] using
    associatedPrimes.finite (A ⧸ I) M

/-- A finite module over a Noetherian quotient has finitely many associated primes over `A`. -/
private lemma assStacks_finite : (assStacks A M).Finite := by
  rw [assStacks_quotient_comap (A := A) (M := M) I]
  exact (assStacks_finite_of_quotient (A := A) (M := M) I).image _

omit [Module A M] [IsScalarTower A (A ⧸ I) M] [Module.Finite (A ⧸ I) M] in
/-- The union of the associated primes over `A ⧸ I` is the set of non-regular elements. -/
private lemma biUnion_assStacks_quotient_eq_compl_regular :
    (⋃ p ∈ assStacks (A ⧸ I) M, (p : Set (A ⧸ I))) =
      (nonZeroSMulDivisors (A ⧸ I) M : Set (A ⧸ I))ᶜ := by
  simp only [assStacks_eq_assPrimes, assPrimes_eq_associatedPrimes,
    biUnion_associatedPrimes_eq_compl_regular]
  ext y
  simp [isSMulRegular_iff_mem_nonZeroSMulDivisors]

omit [IsNoetherianRing (A ⧸ I)] [Module.Finite (A ⧸ I) M] in
/-- The union of the associated primes over `A` is the preimage of the union over `A ⧸ I`. -/
private lemma biUnion_assStacks_quotient_preimage :
    (⋃ p ∈ assStacks A M, (p : Set A)) =
      (Ideal.Quotient.mk I) ⁻¹' (⋃ p ∈ assStacks (A ⧸ I) M, (p : Set (A ⧸ I))) := by
  ext y
  rw [assStacks_quotient_comap (A := A) (M := M) I]
  simp [Set.mem_iUnion, Set.mem_preimage, Set.mem_image]

omit [Module.Finite (A ⧸ I) M] in
/-- The union of the associated primes over `A` is the set of non-regular elements. -/
private lemma biUnion_assStacks_eq_compl_regular :
    (⋃ p ∈ assStacks A M, (p : Set A)) = (nonZeroSMulDivisors A M : Set A)ᶜ := by
  rw [biUnion_assStacks_quotient_preimage (A := A) (M := M) I,
    biUnion_assStacks_quotient_eq_compl_regular (A := A) (M := M) I]
  ext y
  change ¬ (Ideal.Quotient.mk I y ∈ nonZeroSMulDivisors (A ⧸ I) M) ↔
    ¬ (y ∈ nonZeroSMulDivisors A M)
  exact not_congr <|
    (isSMulRegular_iff_mem_nonZeroSMulDivisors (M := M)).symm.trans <|
      (isSMulRegular_quotient_iff (A := A) (M := M) I y).symm.trans <|
        isSMulRegular_iff_mem_nonZeroSMulDivisors (M := M)

/-- An ideal survives the localization at the regular elements exactly when it is contained in
an associated prime. -/
lemma localization_disjoint_iff_exists_assStacks (J : Ideal A) :
    Disjoint (nonZeroSMulDivisors A M : Set A) (J : Set A) ↔ ∃ p ∈ assStacks A M, J ≤ p := by
  classical
  have hcompl := biUnion_assStacks_eq_compl_regular (A := A) (M := M) I
  have hfin := assStacks_finite (A := A) (M := M) I
  constructor
  · intro hdis
    have hsub : (J : Set A) ⊆ ⋃ p ∈ assStacks A M, (p : Set A) := by
      intro y hy
      rw [hcompl]
      intro hyreg
      exact ((Set.disjoint_left.mp hdis) hyreg) hy
    exact (Ideal.subset_union_prime_finite hfin ⊥ ⊥ (fun p hp _ _ => hp.1)).mp hsub
  · rintro ⟨q, hq, hJq⟩
    apply Set.disjoint_left.mpr
    intro y hyreg hyJ
    have hyunion : y ∈ (⋃ p : Ideal A, ⋃ (_ : p ∈ assStacks A M), (p : Set A)) :=
      Set.mem_iUnion₂.mpr ⟨q, hq, hJq hyJ⟩
    rw [hcompl] at hyunion
    exact hyunion hyreg

end AssociatedPrimes

section ClosedFibre

variable {R S N T : Type*} [CommRing R] [CommRing S] [CommRing T] [IsLocalRing R] [Algebra R S]
  [AddCommGroup N] [Module S N]
  [IsNoetherianRing (S ⧸ Ideal.map (algebraMap R S) (maximalIdeal R))]
  [Module.Finite (S ⧸ Ideal.map (algebraMap R S) (maximalIdeal R))
    (N ⧸ (Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S N)))]
  [Algebra S T]
  [IsLocalization
    (nonZeroSMulDivisors S
      (N ⧸ (Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S N)))) T]

/-- The contractions of the primes of the localization are exactly the primes of `S` contained
in an associated prime of the closed-fibre module. -/
@[stacks 05DE "the prime spectrum"]
theorem range_under_localization_nonZeroSMulDivisors :
    Set.range (fun q : PrimeSpectrum T ↦ q.asIdeal.under S) =
      {q : Ideal S | q.IsPrime ∧
        ∃ p ∈ assStacks S
          (N ⧸ (Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S N))), q ≤ p} := by
  classical
  let I : Ideal S := Ideal.map (algebraMap R S) (maximalIdeal R)
  let H := N ⧸ (I • (⊤ : Submodule S N))
  let : Module (S ⧸ I) H := Module.instQuotientIdealSubmoduleHSMulTop N I
  rw [range_under_localization (A := S) (M := H) (T := T)]
  ext q
  exact and_congr_right fun _ => localization_disjoint_iff_exists_assStacks (A := S) (M := H) I q

end ClosedFibre

/-! ### Universal injectivity of the localization map -/

section Homothety

variable {R : Type u} {S : Type v} {N : Type w}
variable [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
variable [Algebra R S] [IsLocalHom (algebraMap R S)]
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
variable [Module.FinitePresentation S N] [Module.Flat R N]

/-- An injective map with flat cokernel stays injective after tensoring with any module. -/
@[ega "0 15.1.15" "special case",
  ega "0 6.1.2" "partial",
  ega "IV 2.1.8" "(i)",
  sga "1 IV 1.1" "(i)"]
private lemma rTensor_injective_of_injective_of_flat_quotient {A M M' Q : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M'] [AddCommGroup Q] [Module A Q]
    (f : M →ₗ[A] M') (hf : Function.Injective f)
    (hflat : Module.Flat A (M' ⧸ LinearMap.range f)) :
    Function.Injective (f.rTensor Q) := by
  let := hflat
  have hl := LinearMap.lTensor_injective_of_exact_of_flat (LinearMap.range f).mkQ
    (Submodule.mkQ_surjective _) f hf (LinearMap.exact_map_mkQ_range f) Q
  intro a b hab
  apply (TensorProduct.comm A M Q).injective
  apply hl
  rw [LinearMap.lTensor_comm, LinearMap.lTensor_comm, hab]

/-- A homothety by an element regular on the closed fibre is injective with flat cokernel. -/
private lemma injective_and_flat_quotient_lsmul
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation)
    (s : nonZeroSMulDivisors S
      (N ⧸ (Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S N)))) :
    Function.Injective (LinearMap.lsmul S N s.1) ∧
      Module.Flat R (N ⧸ LinearMap.range (LinearMap.lsmul S N s.1)) := by
  have hrange : LinearMap.range (LinearMap.lsmul S N s.1) =
      Ideal.span {s.1} • (⊤ : Submodule S N) := by
    rw [Submodule.ideal_span_singleton_smul, Submodule.pointwise_smul_def,
      ← LinearMap.range_eq_map]
    rfl
  obtain ⟨hreg, hflat⟩ :=
    Module.Flat.isSMulRegular_and_flat_quotient_smul_of_isSMulRegular_maximalIdeal hS
      (isSMulRegular_iff_mem_nonZeroSMulDivisors.mpr s.2)
  exact ⟨hreg, hrange ▸ hflat⟩

/-- Every element acting injectively on the closed fibre defines a universally injective
`R`-linear homothety of `N`. -/
@[stacks 05DF "the homotheties"]
lemma universallyInjectivePoly_lsmul_of_nonZeroSMulDivisors
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation)
    (s : nonZeroSMulDivisors S
      (N ⧸ (Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S N)))) :
    UniversallyInjectivePoly (((LinearMap.lsmul S N) s.1).restrictScalars R) := by
  obtain ⟨hinj, hflat⟩ := injective_and_flat_quotient_lsmul hS s
  intro Q _ _
  exact rTensor_injective_of_injective_of_flat_quotient
    ((LinearMap.lsmul S N s.1).restrictScalars R) hinj hflat

end Homothety

end DCAG.UniversalInjectivity

end
