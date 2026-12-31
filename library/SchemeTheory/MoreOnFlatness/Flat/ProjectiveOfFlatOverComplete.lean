/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/ProjectiveOfFlatOverComplete.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.MittagLeffler.Projective
public import SchemeTheory.MoreOnFlatness.Flat.ProjectiveAdicCompletionInjectivity
public import SchemeTheory.MoreOnFlatness.Flat.ProjectiveQuotientAdicCompletion

/-!
# Flat modules over a complete ring with projective reduction

Let $R$ be a Noetherian ring complete with respect to an ideal $I$, let $S$ be an $R$-algebra of
finite type and let $N$ be a finite $S$-module that is flat over $R$. If $N/IN$ is projective over
$R/I$ and $IS + \mathfrak q$ is proper for the associated primes $\mathfrak q$ of the fibres of $N$,
then $N$ is projective over $R$.

## Main results

* `Module.projective_of_flat_of_projective_quotient_of_associatedPrimes`: the criterion

## References

* [Stacks Project, Tag 05DP](https://stacks.math.columbia.edu/tag/05DP)
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Module

/-- A finite module over an `R`-algebra of finite type is countably generated over `R`. -/
private theorem countablyGenerated_of_finite_of_finiteType (R : Type u) [CommRing R]
    (S : Type v) [CommRing S] [Algebra R S] [Algebra.FiniteType R S] (N : Type w)
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N] [Module.Finite S N] :
    Module.CountablyGenerated R N := by
  classical
  obtain ⟨t, ht⟩ := (inferInstance : Algebra.FiniteType R S).1
  let mon (d : t →₀ ℕ) : S := ∏ i ∈ d.support, (i : S) ^ d i
  have hφ : Function.Surjective (MvPolynomial.aeval (R := R) ((↑) : t → S)) := by
    intro x
    have hx : x ∈ (Algebra.adjoin R (↑t : Set S) : Set S) := ht ▸ trivial
    rwa [Algebra.adjoin_eq_range] at hx
  have hmon : Submodule.span R (Set.range mon) = ⊤ := by
    refine top_unique fun s _ => ?_
    obtain ⟨p, rfl⟩ := hφ s
    rw [MvPolynomial.as_sum p, map_sum]
    refine Submodule.sum_mem _ fun d _ => ?_
    rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)
  obtain ⟨gs, hgs⟩ := (Module.finite_def (R := S) (M := N)).mp inferInstance
  refine ⟨Set.image2 (· • ·) (Set.range mon) (gs : Set N),
    (Set.countable_range mon).image2 gs.countable_toSet _, ?_⟩
  rw [Set.image2_smul, Submodule.span_smul_of_span_eq_top hmon, hgs,
    Submodule.restrictScalars_top]

/-- The criterion for a module in a universe above that of `R`. -/
private theorem projective_of_flat_of_projective_quotient_of_associatedPrimes_max (R : Type u)
    (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R) (N : Type (max u w)) [AddCommGroup N]
    [Module S N] [Module R N] [IsScalarTower R S N] [IsNoetherianRing R] [IsAdicComplete I R]
    [Algebra.FiniteType R S] [Module.Finite S N] [Module.Flat R N]
    (hprojective : Module.Projective (R ⧸ I) (N ⧸ I • (⊤ : Submodule R N)))
    (hassociated : ∀ q : PrimeSpectrum S, q.asIdeal ∈ associatedPrimes S
        (N ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField) →
      I.map (algebraMap R S) ⊔ q.asIdeal ≠ ⊤) :
    Module.Projective R N := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  have hUI : UniversallyInjective (AdicCompletion.of I N) :=
    AdicCompletion.universallyInjective_of_flat_of_fibre_associatedPrimes I N hassociated
  have hMLC : IsMittagLeffler.{u, max u w, max u w, max u w, max u w} R (AdicCompletion I N) :=
    AdicCompletion.isMittagLeffler_of_projective_quotient_smul_top N I hprojective
  have hMLN : IsMittagLeffler.{u, max u w, max u w, max u w, max u w} R N := by
    rw [isMittagLeffler_def_iff]
    exact (Function.Exact.mittagLeffler_M₁_and_mittagLeffler_M₂_of_forall_rTensor_injective
      (M₃ := AdicCompletion I N ⧸ LinearMap.range (AdicCompletion.of I N))
      (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _) hUI).1
      ((isMittagLeffler_def_iff R (AdicCompletion I N)).mp hMLC)
  exact Module.Flat.projective_of_isMittagLeffler_of_countablyGenerated R N hMLN
    (countablyGenerated_of_finite_of_finiteType R S N)

/-- Let `R` be a Noetherian ring complete with respect to an ideal `I`, let `S` be an `R`-algebra of
finite type and let `N` be a finite `S`-module that is flat over `R`. If `N/IN` is projective over
`R/I` and `IS + q` is proper for every prime `q` of `S` that is an associated prime of the fibre
`N ⊗[R] κ(p)` over `p = R ∩ q`, then `N` is projective over `R`. -/
@[stacks 05DP]
theorem projective_of_flat_of_projective_quotient_of_associatedPrimes (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R) (N : Type w) [AddCommGroup N]
    [Module S N] [Module R N] [IsScalarTower R S N] [IsNoetherianRing R] [IsAdicComplete I R]
    [Algebra.FiniteType R S] [Module.Finite S N] [Module.Flat R N]
    (hprojective : Module.Projective (R ⧸ I) (N ⧸ I • (⊤ : Submodule R N)))
    (hassociated : ∀ q : PrimeSpectrum S, q.asIdeal ∈ associatedPrimes S
        (N ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField) →
      I.map (algebraMap R S) ⊔ q.asIdeal ≠ ⊤) :
    Module.Projective R N := by
  let e : ULift.{max u w} N ≃ₗ[R] N := ULift.moduleEquiv
  let eS : ULift.{max u w} N ≃ₗ[S] N := ULift.moduleEquiv
  have : Module.Projective (R ⧸ I)
      (ULift.{max u w} N ⧸ I • (⊤ : Submodule R (ULift.{max u w} N))) :=
    .of_equiv' (LinearEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      (Submodule.Quotient.equiv (I • ⊤) (I • (⊤ : Submodule R N)) e (by simp))).symm
  have := projective_of_flat_of_projective_quotient_of_associatedPrimes_max R S I
    (ULift.{max u w} N) this fun q hq ↦ hassociated q (AssociatedPrimes.mem_iff.2
      ((TensorProduct.AlgebraTensorModule.congr eS (LinearEquiv.refl R _)).isAssociatedPrime_iff.1
        (AssociatedPrimes.mem_iff.1 hq)))
  exact Module.Projective.of_equiv' e

end Module

end
