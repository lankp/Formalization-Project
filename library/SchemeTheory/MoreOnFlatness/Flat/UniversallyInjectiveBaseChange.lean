/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/UniversallyInjectiveBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Tactic.ENatToNat
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Flat.RegularSequenceOverBase
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Noetherian.Spec

/-!
# Elements regular on the closed fibre

Let $R → S$ be a local homomorphism of local rings, let $N$ be an $S$-module and let $Σ$ be the set
of elements of $S$ that are regular on $N/\mathfrak m_R N$.

## Main results

* `DCAG.UniversalInjectivity.range_under_localization_nonZeroSMulDivisors`: the primes of $Σ^{-1}S$
  are the primes of $S$ contained in an associated prime of $N/\mathfrak m_R N$
* `DCAG.UniversalInjectivity.universallyInjectivePoly_lsmul_of_nonZeroSMulDivisors`: if $R → S$ is
  essentially of finite presentation and $N$ is of finite presentation over $S$ and flat over $R$,
  then multiplication by an element of $Σ$ on $N$ is universally injective over $R$

## References

* [Stacks Project, Tag 05DE](https://stacks.math.columbia.edu/tag/05DE)
* [Stacks Project, Tag 05DF](https://stacks.math.columbia.edu/tag/05DF)
-/

@[expose] public section

open IsLocalRing
open scoped TensorProduct

universe u v w x

namespace DCAG.UniversalInjectivity

section AssociatedPrimes

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- The primes of the localization of `A` at the elements regular on `M` are the primes of `A`
without elements regular on `M`. -/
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

/-- The associated primes over `A` of an `A ⧸ I`-module are the inverse images of its associated
primes over `A ⧸ I`. -/
private lemma assStacks_quotient_comap (I : Ideal A) [Module (A ⧸ I) M]
    [IsScalarTower A (A ⧸ I) M] :
    strictlyAssociatedPrimes A M =
      (fun p : Ideal (A ⧸ I) => p.comap (Ideal.Quotient.mk I)) '' strictlyAssociatedPrimes (A ⧸ I) M
        :=
  (image_comap_strictlyAssociatedPrimes_quotient I).symm

/-- An element of `A` is regular on an `A ⧸ I`-module if and only if its class is. -/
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
/-- A finite module over a Noetherian quotient `A ⧸ I` has finitely many associated primes over
`A ⧸ I`. -/
private lemma assStacks_finite_of_quotient : (strictlyAssociatedPrimes (A ⧸ I) M).Finite := by
  simpa only [strictlyAssociatedPrimes_eq_associatedPrimes] using associatedPrimes.finite (A ⧸ I) M

/-- A finite module over a Noetherian quotient has finitely many associated primes over `A`. -/
private lemma assStacks_finite : (strictlyAssociatedPrimes A M).Finite := by
  rw [← image_comap_strictlyAssociatedPrimes_quotient I]
  exact (assStacks_finite_of_quotient (A := A) (M := M) I).image _

omit [Module A M] [IsScalarTower A (A ⧸ I) M] [Module.Finite (A ⧸ I) M] in
/-- The union of the associated primes over `A ⧸ I` is the set of the elements that are not regular.
-/
private lemma biUnion_assStacks_quotient_eq_compl_regular :
    (⋃ p ∈ strictlyAssociatedPrimes (A ⧸ I) M, (p : Set (A ⧸ I))) =
      (nonZeroSMulDivisors (A ⧸ I) M : Set (A ⧸ I))ᶜ := by
  simp only [strictlyAssociatedPrimes_eq_associatedPrimes,
    biUnion_associatedPrimes_eq_compl_regular]
  ext y
  simp [isSMulRegular_iff_mem_nonZeroSMulDivisors]

omit [IsNoetherianRing (A ⧸ I)] [Module.Finite (A ⧸ I) M] in
/-- The union of the associated primes over `A` is the inverse image of the union of those over
`A ⧸ I`. -/
private lemma biUnion_assStacks_quotient_preimage :
    (⋃ p ∈ strictlyAssociatedPrimes A M, (p : Set A)) =
      (Ideal.Quotient.mk I) ⁻¹' (⋃ p ∈ strictlyAssociatedPrimes (A ⧸ I) M, (p : Set (A ⧸ I))) := by
  ext y
  rw [← image_comap_strictlyAssociatedPrimes_quotient I]
  simp [Set.mem_iUnion, Set.mem_preimage, Set.mem_image]

omit [Module.Finite (A ⧸ I) M] in
/-- The union of the associated primes over `A` is the set of the elements that are not regular. -/
private lemma biUnion_assStacks_eq_compl_regular :
    (⋃ p ∈ strictlyAssociatedPrimes A M, (p : Set A)) = (nonZeroSMulDivisors A M : Set A)ᶜ := by
  rw [biUnion_assStacks_quotient_preimage (A := A) (M := M) I,
    biUnion_assStacks_quotient_eq_compl_regular (A := A) (M := M) I]
  ext y
  change ¬ (Ideal.Quotient.mk I y ∈ nonZeroSMulDivisors (A ⧸ I) M) ↔
    ¬ (y ∈ nonZeroSMulDivisors A M)
  exact not_congr <|
    (isSMulRegular_iff_mem_nonZeroSMulDivisors (M := M)).symm.trans <|
      (isSMulRegular_quotient_iff (A := A) (M := M) I y).symm.trans <|
        isSMulRegular_iff_mem_nonZeroSMulDivisors (M := M)

/-- Let `M` be a finite module over a Noetherian quotient `A ⧸ I`. An ideal of `A` contains no
element regular on `M` if and only if it is contained in an associated prime of `M`. -/
lemma localization_disjoint_iff_exists_assStacks (J : Ideal A) :
    Disjoint (nonZeroSMulDivisors A M : Set A) (J : Set A) ↔
      ∃ p ∈ strictlyAssociatedPrimes A M, J ≤ p := by
  classical
  have hcompl := biUnion_assStacks_eq_compl_regular (A := A) (M := M) I
  have hfin := assStacks_finite (A := A) (M := M) I
  constructor
  · intro hdis
    have hsub : (J : Set A) ⊆ ⋃ p ∈ strictlyAssociatedPrimes A M, (p : Set A) := by
      intro y hy
      rw [hcompl]
      intro hyreg
      exact ((Set.disjoint_left.mp hdis) hyreg) hy
    exact (Ideal.subset_union_prime_finite hfin ⊥ ⊥ (fun p hp _ _ => hp.1)).mp hsub
  · rintro ⟨q, hq, hJq⟩
    apply Set.disjoint_left.mpr
    intro y hyreg hyJ
    have hyunion : y ∈ (⋃ p : Ideal A, ⋃ (_ : p ∈ strictlyAssociatedPrimes A M), (p : Set A)) :=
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

/-- The primes of the localization of `S` at the elements regular on `N ⧸ 𝔪_R N` are the primes of
`S` contained in an associated prime of `N ⧸ 𝔪_R N`. -/
@[stacks 05DE "the prime spectrum"]
theorem range_under_localization_nonZeroSMulDivisors :
    Set.range (fun q : PrimeSpectrum T ↦ q.asIdeal.under S) =
      {q : Ideal S | q.IsPrime ∧
        ∃ p ∈ strictlyAssociatedPrimes S
          (N ⧸ (Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S N))), q ≤ p} := by
  classical
  let I : Ideal S := Ideal.map (algebraMap R S) (maximalIdeal R)
  let H := N ⧸ (I • (⊤ : Submodule S N))
  let : Module (S ⧸ I) H := Module.instQuotientIdealSubmoduleHSMulTop N I
  rw [range_under_localization (A := S) (M := H) (T := T)]
  ext q
  exact and_congr_right fun _ => localization_disjoint_iff_exists_assStacks (A := S) (M := H) I q

end ClosedFibre

section Homothety

variable {R : Type u} {S : Type v} {N : Type w}
variable [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
variable [Algebra R S] [IsLocalHom (algebraMap R S)]
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
variable [Module.FinitePresentation S N] [Module.Flat R N]

/-- An injective linear map with flat cokernel remains injective after the tensor product with a
module. -/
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

/-- Multiplication on `N` by an element regular on the closed fibre is injective with cokernel flat
over `R`. -/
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

/-- Multiplication on `N` by an element regular on `N ⧸ 𝔪_R N` is universally injective over `R`. -/
@[stacks 05DF "the homotheties"]
lemma universallyInjectivePoly_lsmul_of_nonZeroSMulDivisors
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation)
    (s : nonZeroSMulDivisors S
      (N ⧸ (Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S N)))) :
    LocalizationCriteria.UniversallyInjective (((LinearMap.lsmul S N) s.1).restrictScalars R) := by
  obtain ⟨hinj, hflat⟩ := injective_and_flat_quotient_lsmul hS s
  intro Q _ _
  exact rTensor_injective_of_injective_of_flat_quotient
    ((LinearMap.lsmul S N s.1).restrictScalars R) hinj hflat

end Homothety

end DCAG.UniversalInjectivity

end
