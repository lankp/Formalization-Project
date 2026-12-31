/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AssociatedPrime/FlatOverValuationRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Flat.Finiteness

/-!
# Associated primes in the closed fibre of a flat module over a valuation ring

Let `A` be a valuation ring, `A → B` a local map essentially of finite type, and `N` a finite
`B`-module that is flat over `A`.

## Main results

* `exists_smul_eq_of_mem_smul_top`: an element of `I N` is of the form `a n` with `a ∈ I`.
* `injective_smul_of_mem_smul_top`: multiplication by `g ∈ B` is injective on `N` if it is so on
  `N/𝔪_A N`.
* `maximalIdeal_mem_associatedPrimes_quotient`: let `q` be a prime of `B` associated to `N` after
  localization at `q` with `√(q + 𝔪_A B) = 𝔪_B`. Then `𝔪_B` is an associated prime of `N/𝔪_A N`.

## Implementation notes

The ring `B` need not be Noetherian. Hence the hypothesis on `q` is the one after localization,
which is weaker.

## References

* [Stacks Project, Tag 0GSI](https://stacks.math.columbia.edu/tag/0GSI)
* [Stacks Project, Tag 0GSG](https://stacks.math.columbia.edu/tag/0GSG)
* [Stacks Project, Tag 0GSE](https://stacks.math.columbia.edu/tag/0GSE)
-/

@[expose] public section

open IsLocalRing Submodule

namespace DCAG.ValuationRingFibre

/-- Over a valuation ring every element of `I • (⊤ : Submodule A N)` is already a single
multiple `a • n` with `a ∈ I`: the finitely many coefficients occurring in a sum are totally
ordered by divisibility, so one of them divides the rest. -/
theorem exists_smul_eq_of_mem_smul_top {A : Type*} [CommRing A] [IsDomain A] [ValuationRing A]
    {N : Type*} [AddCommGroup N] [Module A N] {I : Ideal A} {x : N}
    (hx : x ∈ I • (⊤ : Submodule A N)) : ∃ a ∈ I, ∃ n : N, x = a • n := by
  refine Submodule.smul_induction_on hx (fun a ha n _ ↦ ⟨a, ha, n, rfl⟩) ?_
  rintro x y ⟨a, ha, n, rfl⟩ ⟨b, hb, m, rfl⟩
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond a b
  · exact ⟨a, ha, n + c • m, by rw [smul_add, ← hc, mul_smul]⟩
  · exact ⟨b, hb, c • n + m, by rw [smul_add, ← hc, mul_smul]⟩

section Bridge

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {N : Type*} [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]

/-- Locality of `A → B` turns `𝔪_A`-multiples into `𝔪_B`-multiples. -/
theorem smul_le_restrictScalars_maximalIdeal_smul [IsLocalRing A] [IsLocalRing B]
    [IsLocalHom (algebraMap A B)] (K : Submodule B N) :
    maximalIdeal A • (K.restrictScalars A)
      ≤ Submodule.restrictScalars A (maximalIdeal B • K) := by
  refine Submodule.smul_le.2 fun a ha x hx ↦ ?_
  rw [Submodule.restrictScalars_mem, ← IsScalarTower.algebraMap_smul B a x]
  refine Submodule.smul_mem_smul ?_ ((Submodule.restrictScalars_mem A K x).mp hx)
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact fun h ↦ (IsLocalRing.mem_maximalIdeal a).mp ha (isUnit_of_map_unit _ a h)

end Bridge

/-- If multiplication by `g : B` is injective on the closed fibre `N/𝔪_A N`, then it is injective on
`N`. -/
theorem injective_smul_of_mem_smul_top
    {A B N : Type*} [CommRing A] [IsDomain A] [ValuationRing A]
    [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Algebra.EssFiniteType A B]
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    [Module.Finite B N] [Module.Flat A N] {g : B}
    (hg : ∀ n : N, g • n ∈ (maximalIdeal A).map (algebraMap A B) • (⊤ : Submodule B N) →
      n ∈ (maximalIdeal A).map (algebraMap A B) • (⊤ : Submodule B N)) :
    Function.Injective (LinearMap.lsmul B N g) := by
  have htf : Module.IsTorsionFree A N := Module.Flat.isTorsionFree
  set u : N →ₗ[B] N := LinearMap.lsmul B N g with hu
  have : Module.Flat A (LinearMap.range u) := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  have : Module.FinitePresentation B (LinearMap.range u) :=
    (essentiallyOfFinitePresentation_and_finitePresentation_of_flat_of_valuationRing
      (A := A) (B := B) (M := LinearMap.range u)).2 inferInstance inferInstance
  have hfg : (LinearMap.ker u).FG := by
    rw [← LinearMap.ker_rangeRestrict u]
    exact Module.FinitePresentation.fg_ker u.rangeRestrict u.surjective_rangeRestrict
  have hstep : (LinearMap.ker u).restrictScalars A
      ≤ maximalIdeal A • ((LinearMap.ker u).restrictScalars A) := by
    intro x hx
    have hgx : g • x = 0 := hx
    have hmem : x ∈ maximalIdeal A • (⊤ : Submodule A N) := by
      rw [← Submodule.restrictScalars_top A B N, ← Ideal.smul_restrictScalars]
      exact hg x (by rw [hgx]; exact Submodule.zero_mem _)
    obtain ⟨a, ha, n, rfl⟩ := exists_smul_eq_of_mem_smul_top hmem
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · refine Submodule.smul_mem_smul ha ?_
      have : a • (g • n) = a • (0 : N) := by rwa [smul_zero, ← smul_comm]
      simpa [hu, LinearMap.mem_ker] using LinearMap.lsmul_injective (M := N) ha0 this
  have hK : LinearMap.ker u ≤ maximalIdeal B • LinearMap.ker u := fun x hx ↦
    (Submodule.restrictScalars_mem A _ x).mp
      (smul_le_restrictScalars_maximalIdeal_smul (LinearMap.ker u)
        (hstep ((Submodule.restrictScalars_mem A _ x).mpr hx)))
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal B) (LinearMap.ker u) hfg hK
    (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal B) bot_ne_top).symm)

/-- Let `F` be a finite `R`-module killed by an ideal `J` with `R ⧸ J` Noetherian. If no element of
an ideal `q` acts injectively on `F`, then `q ⊔ J` lies in an associated prime of `F`. -/
private lemma exists_mem_associatedPrimes_sup_le {R F : Type*} [CommRing R] [AddCommGroup F]
    [Module R F] [Module.Finite R F] {q J : Ideal R} [IsNoetherianRing (R ⧸ J)]
    (hJ : Module.IsTorsionBySet R F (J : Set R)) (hq : ∀ g ∈ q, ¬ IsSMulRegular F g) :
    ∃ P ∈ associatedPrimes R F, q ⊔ J ≤ P := by
  let := hJ.module
  have : IsScalarTower R (R ⧸ J) F := hJ.isScalarTower
  have : Module.Finite (R ⧸ J) F := .of_restrictScalars_finite R _ _
  obtain ⟨P, ⟨hP, x, hx⟩, hle⟩ := (Ideal.subset_union_prime_finite
    (associatedPrimes.finite (R ⧸ J) F) (f := id) (I := q.map (Ideal.Quotient.mk J)) 0 0
    fun i hi _ _ ↦ hi.isPrime).1 fun g' hg' ↦ by
      obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hg'
      refine biUnion_associatedPrimes_eq_zero_divisors (R ⧸ J) F ▸ ?_
      by_contra h
      refine hq g hg (IsSMulRegular.of_right_eq_zero_of_smul fun x hx ↦ ?_)
      by_contra hx0
      exact h ⟨x, hx0, hx⟩
  refine ⟨P.comap (Ideal.Quotient.mk J), ⟨hP.comap _, x, ?_⟩,
    sup_le (Ideal.map_le_iff_le_comap.1 hle) fun a ha ↦ ?_⟩
  · rw [hx]
    exact Ideal.comap_radical _ _
  · rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact P.zero_mem

/-- If the maximal ideal of `R_q` is an associated prime of `M_q`, then no element of `q` acts
injectively on `M`. -/
private lemma not_isSMulRegular_of_maximalIdeal_mem_associatedPrimes {R M Rq Mq : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] {q : Ideal R} [q.IsPrime] [CommRing Rq]
    [Algebra R Rq] [IsLocalization.AtPrime Rq q] [IsLocalRing Rq] [AddCommGroup Mq] [Module R Mq]
    [Module Rq Mq] [IsScalarTower R Rq Mq] (l : M →ₗ[R] Mq) [IsLocalizedModule q.primeCompl l]
    (hq : maximalIdeal Rq ∈ associatedPrimes Rq Mq) {g : R} (hg : g ∈ q) : ¬ IsSMulRegular M g := by
  intro h
  obtain ⟨hm, ξ, hξ⟩ := hq
  have hgm := (IsLocalization.AtPrime.to_map_mem_maximal_iff Rq q g).2 hg
  rw [hξ] at hgm
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.1 hgm
  have h0 : ξ = 0 := (h.of_isLocalizedModule Rq q.primeCompl l).pow k <| by
    simpa using Submodule.mem_colon_singleton.1 hk
  refine hm.ne_top ?_
  rw [hξ, h0]
  exact (Ideal.eq_top_iff_one _).2 (Ideal.mem_radical_iff.2 ⟨1, by simp⟩)

section Main

variable {A B N : Type*} [CommRing A] [IsDomain A] [ValuationRing A]
  [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
  [Algebra.EssFiniteType A B]
  [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
  [Module.Finite B N] [Module.Flat A N]

/-- Let `A` be a valuation ring, `A → B` a local map essentially of finite type, and `N` a finite
`B`-module that is flat over `A`. Let `q` be a prime of `B` such that the maximal ideal of `B_q` is
an associated prime of `N_q`, with `√(q + 𝔪_A B) = 𝔪_B`. Then `𝔪_B` is an associated prime of
`N/𝔪_A N`. -/
theorem maximalIdeal_mem_associatedPrimes_quotient {q : Ideal B} [q.IsPrime]
    {Bq Nq : Type*} [CommRing Bq] [Algebra B Bq] [IsLocalization.AtPrime Bq q] [IsLocalRing Bq]
    [AddCommGroup Nq] [Module B Nq] [Module Bq Nq] [IsScalarTower B Bq Nq]
    (l : N →ₗ[B] Nq) [IsLocalizedModule q.primeCompl l]
    (hqrad : (q ⊔ (maximalIdeal A).map (algebraMap A B)).radical = maximalIdeal B)
    (hq : maximalIdeal Bq ∈ associatedPrimes Bq Nq) :
    maximalIdeal B ∈ associatedPrimes B
      (N ⧸ ((maximalIdeal A).map (algebraMap A B) • (⊤ : Submodule B N))) := by
  let : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  have : IsNoetherianRing (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    Algebra.EssFiniteType.isNoetherianRing (A ⧸ maximalIdeal A) _
  obtain ⟨P, hP, hle⟩ := exists_mem_associatedPrimes_sup_le (q := q)
    (J := (maximalIdeal A).map (algebraMap A B))
    (F := N ⧸ ((maximalIdeal A).map (algebraMap A B) • (⊤ : Submodule B N)))
    (fun x a ↦ by
      obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul a.2 Submodule.mem_top)
    fun g hg h ↦ not_isSMulRegular_of_maximalIdeal_mem_associatedPrimes l hq hg <|
      injective_smul_of_mem_smul_top (A := A) fun n hn ↦ by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul] at hn
        exact (Submodule.Quotient.mk_eq_zero _).1 (IsSMulRegular.right_eq_zero_of_smul h hn)
  have := hP.isPrime
  rwa [← (maximalIdeal.isMaximal B).eq_of_le this.ne_top
    (hqrad ▸ (Ideal.radical_mono hle).trans this.radical.le)] at hP

end Main

end DCAG.ValuationRingFibre
