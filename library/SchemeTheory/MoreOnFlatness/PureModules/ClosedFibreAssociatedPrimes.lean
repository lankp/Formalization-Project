/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/PureModules/ClosedFibreAssociatedPrimes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.MoreOnFlatness.Flat.UniversallyInjectiveBaseChange
public import SchemeTheory.MoreOnFlatness.PureModules.UniversalInjectivity

/-!
# Associated primes of fibres of a projective module over a local ring

Let `R` be a local ring with maximal ideal `𝔪`, `S` an `R`-algebra with `S / 𝔪 S` Noetherian
and `N` an `S`-module, projective over `R`, with `N / 𝔪 N` finite over `S / 𝔪 S`.

## Main results

* `DCAG.PureModules.associatedPrime_add_map_maximalIdeal_ne_top`: an associated prime `q` of a fibre
  of `N` satisfies `q + 𝔪 S ≠ S`.

## References

* [Stacks Project, Tag 05FV](https://stacks.math.columbia.edu/tag/05FV)
-/

@[expose] public section

namespace DCAG.PureModules

universe u v w

open scoped _root_.TensorProduct

/-- An element `r` belongs to the annihilator of `x` if and only if `r x = 0`. -/
private theorem mem_bot_colon_span_singleton_iff {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (r : R) (x : M) :
    r ∈ (⊥ : Submodule R M).colon (Submodule.span R {x}) ↔ r • x = 0 := by
  simp

/-- An injective linear map carries associated primes to associated primes. -/
private theorem associated_map_injective {S M M' : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
    (f : M →ₗ[S] M') (hf : Function.Injective f) {q : Ideal S}
    (hq : IsStrictlyAssociatedPrime S M q) : IsStrictlyAssociatedPrime S M' q := by
  rcases hq with ⟨hp, x, hx⟩
  refine ⟨hp, f x, Submodule.ext fun r => ?_⟩
  rw [mem_bot_colon_span_singleton_iff, ← hx, mem_bot_colon_span_singleton_iff]
  exact ⟨fun hr => hf (by simpa only [map_smul, map_zero] using hr),
    fun hr => by simpa only [map_smul, map_zero] using congrArg f hr⟩

/-- If the elements of `σ` act injectively on `M`, then `σ` does not meet the associated primes. -/
private theorem disjoint_of_isAssociatedPrimeStacks {S M : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] (σ : Submonoid S)
    (h : ∀ s ∈ σ, Function.Injective fun x : M ↦ s • x) {q : Ideal S}
    (hq : IsStrictlyAssociatedPrime S M q) : Disjoint (σ : Set S) (q : Set S) := by
  obtain ⟨hq, y, rfl⟩ := hq
  refine Set.disjoint_left.mpr fun s hs hsq ↦ hq.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
  rw [SetLike.mem_coe, mem_bot_colon_span_singleton_iff] at hsq
  rw [mem_bot_colon_span_singleton_iff, one_smul]
  exact h s hs (hsq.trans (smul_zero s).symm)

/-- The associated primes of `N / I N` contain `I`. -/
private theorem le_of_isAssociatedPrimeStacks_quotient {S N : Type*} [CommRing S]
    [AddCommGroup N] [Module S N] {I p : Ideal S}
    (hp : IsStrictlyAssociatedPrime S (N ⧸ I • (⊤ : Submodule S N)) p) : I ≤ p := by
  obtain ⟨_, z, rfl⟩ := hp
  intro s hs
  obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [mem_bot_colon_span_singleton_iff, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul hs Submodule.mem_top

/-- Let `N` be projective over the local ring `R`, with `N / 𝔪 N` finite over the Noetherian ring
`S / 𝔪 S`.  Then every associated prime `q` of `N ⊗[R] Q` satisfies `q + 𝔪 S ≠ S`. -/
private theorem associatedPrime_tensor_add_map_maximalIdeal_ne_top
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R]
    (N : Type (max v w)) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.Projective R N]
    [IsNoetherianRing (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))]
    [Module.Finite (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))
      (N ⧸ ((IsLocalRing.maximalIdeal R).map (algebraMap R S) • (⊤ : Submodule S N)))]
    (Q : Type (max v w)) [AddCommGroup Q] [Module R Q] {q : Ideal S}
    (hq : IsStrictlyAssociatedPrime S (N ⊗[R] Q) q) :
    q + (IsLocalRing.maximalIdeal R).map (algebraMap R S) ≠ ⊤ := by
  let I : Ideal S := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
  let σ := nonZeroSMulDivisors S (N ⧸ I • (⊤ : Submodule S N))
  let j : N ⊗[R] Q →ₗ[S] LocalizedModule σ N ⊗[R] Q :=
    TensorProduct.AlgebraTensorModule.rTensor R Q (LocalizedModule.mkLinearMap σ N)
  have hj : Function.Injective j :=
    DCAG.UniversalInjectivity.universallyInjective_localizedModule_mkLinearMap.{u, v, w} Q
  have hσ (s) (hs : s ∈ σ) : Function.Injective fun z : LocalizedModule σ N ⊗[R] Q ↦ s • z :=
    fun z z' h ↦ (IsLocalization.map_units (Localization σ) ⟨s, hs⟩).smul_bijective.injective
      (by simpa using h)
  have hdisj : Disjoint (σ : Set S) (q : Set S) :=
    disjoint_of_isAssociatedPrimeStacks σ hσ (associated_map_injective j hj hq)
  obtain ⟨p, hp, hqp⟩ :=
    (DCAG.UniversalInjectivity.localization_disjoint_iff_exists_assStacks I q).mp hdisj
  exact fun h ↦ hp.1.ne_top
    (top_le_iff.mp (h ▸ sup_le hqp (le_of_isAssociatedPrimeStacks_quotient hp)))

/-- Let `N` be projective over the local ring `R`, with `N / 𝔪 N` finite over the Noetherian ring
`S / 𝔪 S`.  Then every associated prime `q` of the fibre of `N` over the prime ideal of `R` below
`q` satisfies `q + 𝔪 S ≠ S`. -/
@[stacks 05FV]
theorem associatedPrime_add_map_maximalIdeal_ne_top
    (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R]
    (N : Type w) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.Projective R N]
    [IsNoetherianRing (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))]
    [Module.Finite (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))
      (N ⧸ ((IsLocalRing.maximalIdeal R).map (algebraMap R S) • (⊤ : Submodule S N)))]
    (q : PrimeSpectrum S)
    (hq : IsStrictlyAssociatedPrime S
      (N ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField) q.asIdeal) :
    q.asIdeal + (IsLocalRing.maximalIdeal R).map (algebraMap R S) ≠ ⊤ := by
  let I : Ideal S := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
  let N' := ULift.{max u v w} N
  let eN : N ≃ₗ[S] N' := (ULift.moduleEquiv (R := S) (M := N)).symm
  let eQ : (N ⧸ I • (⊤ : Submodule S N)) ≃ₗ[S] N' ⧸ I • (⊤ : Submodule S N') :=
    Submodule.Quotient.equiv _ _ eN (by simp [eN, Submodule.map_smul''])
  have : Module.Finite (S ⧸ I) (N' ⧸ I • (⊤ : Submodule S N')) :=
    Module.Finite.equiv (eQ.extendScalarsOfSurjective Ideal.Quotient.mk_surjective)
  have : Module.Projective R N' := Module.Projective.of_equiv (eN.restrictScalars R)
  let k := (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField
  let e : (N ⊗[R] k) ≃ₗ[S] N' ⊗[R] ULift.{max u v w} k :=
    TensorProduct.AlgebraTensorModule.congr eN (ULift.moduleEquiv (R := R) (M := k)).symm
  exact associatedPrime_tensor_add_map_maximalIdeal_ne_top.{u, v, max u w} N' _
    (associated_map_injective e.toLinearMap e.injective hq)

end DCAG.PureModules
