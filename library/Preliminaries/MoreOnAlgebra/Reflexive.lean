/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/Reflexive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.LocalizedEquiv
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Regular.RegularSequence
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
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.GroupTheory.GroupAction.Ring
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Preliminaries.CommutativeAlgebra.AssociatedPrime.Injective
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.CommutativeAlgebra.Depth.ShortExact
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import Preliminaries.Topology.Dimension.Krull
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.Depth.Criteria

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

universe u v w x

/-!
# Reflexive modules

A module is *reflexive* when the canonical evaluation map into its double dual, the *reflexive
hull*, is an isomorphism. This file develops the theory of reflexive modules over Noetherian
domains: the comparison with torsion-freeness, the characterisation by short exact sequences with
finite free middle term, stability under `Hom` and under flat base change, the local criteria in
terms of depth and associated primes, the description over a normal domain by Serre's condition
`(S₂)` and as an intersection of height-one localisations, and a counterexample showing that a
finite reflexive `(S₂)` module can live over a ring which is not itself `(S₂)`.

## Main results

* `bijective_of_bijective_localized_or_depth_two_and_notMem_associatedPrimes`,
  `bijective_of_bijective_localized_or_depth_two_of_isTorsionFree`,
  `isReflexive_iff_localized_isReflexive_or_depth_two`: the local criteria.

## References

* [Stacks Project, Tag 0AUZ](https://stacks.math.columbia.edu/tag/0AUZ)
* [Stacks Project, Tag 0AV0](https://stacks.math.columbia.edu/tag/0AV0)
* [Stacks Project, Tag 0AV2](https://stacks.math.columbia.edu/tag/0AV2)
* [Stacks Project, Tag 0AV3](https://stacks.math.columbia.edu/tag/0AV3)
* [Stacks Project, Tag 0AV4](https://stacks.math.columbia.edu/tag/0AV4)
* [Stacks Project, Tag 0AV5](https://stacks.math.columbia.edu/tag/0AV5)
* [Stacks Project, Tag 0AV6](https://stacks.math.columbia.edu/tag/0AV6)
* [Stacks Project, Tag 0AV8](https://stacks.math.columbia.edu/tag/0AV8)
* [Stacks Project, Tag 0AV9](https://stacks.math.columbia.edu/tag/0AV9)
* [Stacks Project, Tag 0AVA](https://stacks.math.columbia.edu/tag/0AVA)
* [Stacks Project, Tag 0AVB](https://stacks.math.columbia.edu/tag/0AVB)
* [Stacks Project, Tag 0AVC](https://stacks.math.columbia.edu/tag/0AVC)
* [Stacks Project, Tag 0B36](https://stacks.math.columbia.edu/tag/0B36)
* [Stacks Project, Tag 0BM4](https://stacks.math.columbia.edu/tag/0BM4)
* [Stacks Project, Tag 0EB8](https://stacks.math.columbia.edu/tag/0EB8)
* [Stacks Project, Tag 0EB9](https://stacks.math.columbia.edu/tag/0EB9)
* [Stacks Project, Tag 0EBA](https://stacks.math.columbia.edu/tag/0EBA)
* [Stacks Project, Tag 0EBB](https://stacks.math.columbia.edu/tag/0EBB)
-/

/-! ### Shared helpers

The lemmas of this section are used by several of the results below; each of them is recorded once
here rather than once per result. -/

/-- At a prime `p`, the maximal ideal of the localized ring is an associated prime of the
localized module exactly when `p` is an associated prime of the module. -/
private lemma maximalIdeal_mem_associatedPrimes_localized_iff
    {R M : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (p : Ideal R) [p.IsPrime] :
    IsLocalRing.maximalIdeal (Localization.AtPrime p) ∈
        associatedPrimes (Localization.AtPrime p) (LocalizedModule p.primeCompl M) ↔
      p ∈ associatedPrimes R M := by
  rw [←
    Module.associatedPrimes.preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule
    p.primeCompl (Localization.AtPrime p) (LocalizedModule.mkLinearMap p.primeCompl M)]
  change (Ideal.comap (algebraMap R (Localization.AtPrime p))
    (IsLocalRing.maximalIdeal (Localization.AtPrime p)) ∈ associatedPrimes R M) ↔ _
  rw [show Ideal.comap (algebraMap R (Localization.AtPrime p))
    (IsLocalRing.maximalIdeal (Localization.AtPrime p)) = p from
      Localization.AtPrime.under_maximalIdeal]

/-! ### Reflexive and finite modules over a domain

Over a domain a reflexive module is torsion-free, and for a finite module the canonical evaluation
map into the reflexive hull is injective with torsion kernel and cokernel. -/

/-! ### Detecting isomorphisms by local depth and associated primes -/

/-- A map from a finite module is injective if, at every prime, it is bijective after localization
or the localized source has depth at least two. -/
private lemma injective_of_bijective_localized_or_depth_two
    {R M N : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N)
    (h : ∀ (p : Ideal R) (_ : p.IsPrime),
      Function.Bijective (LocalizedModule.map p.primeCompl φ) ∨
        2 ≤ Module.depth (Localization.AtPrime p)
          (IsLocalRing.maximalIdeal (Localization.AtPrime p))
          (LocalizedModule p.primeCompl M)) :
    Function.Injective φ :=
  injective_of_injective_localized_at_associatedPrimes φ fun p hp =>
    (h p hp).imp Function.Bijective.injective fun hdepth hpM => by
      have hz := (Module.depth_localized_eq_zero_iff ⟨p, hp⟩).2 hpM
      rw [hz] at hdepth
      simp at hdepth

/-- The special case of Stacks 0AV8 in which the target is finite as well. -/
private theorem bijective_of_local_depth_of_finite_target
    {R M N : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] (φ : M →ₗ[R] N)
    (h : ∀ (p : Ideal R) (_ : p.IsPrime),
      Function.Bijective (LocalizedModule.map p.primeCompl φ) ∨
        2 ≤ Module.depth (Localization.AtPrime p)
          (IsLocalRing.maximalIdeal (Localization.AtPrime p))
          (LocalizedModule p.primeCompl M) ∧ p ∉ associatedPrimes R N) :
    Function.Bijective φ := by
  have hinj : Function.Injective φ :=
    injective_of_bijective_localized_or_depth_two φ fun p hp => (h p hp).imp_right And.left
  refine ⟨hinj, ?_⟩
  rw [← LinearMap.range_eq_top]
  apply (Submodule.Quotient.subsingleton_iff).mp
  let Q := N ⧸ LinearMap.range φ
  suffices Subsingleton Q by exact this
  by_contra hQ
  have : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hQ
  obtain ⟨p, hpQ⟩ := associatedPrimes.nonempty R Q
  have hp : p.IsPrime := hpQ.1
  let Rp := Localization.AtPrime p
  let Mp := LocalizedModule p.primeCompl M
  let Np := LocalizedModule p.primeCompl N
  let Qp := LocalizedModule p.primeCompl Q
  have hQdepth : Module.depth Rp (IsLocalRing.maximalIdeal Rp) Qp = 0 :=
    (Module.depth_localized_eq_zero_iff ⟨p, hp⟩).2 hpQ
  have hsurj := LocalizedModule.map_surjective p.primeCompl
    (Submodule.mkQ (LinearMap.range φ)) (Submodule.mkQ_surjective _)
  have hexact := LocalizedModule.map_exact p.primeCompl φ
    (Submodule.mkQ (LinearMap.range φ)) (LinearMap.exact_map_mkQ_range φ)
  rcases h p hp with hbij | hdepth
  · have : Subsingleton Qp := ⟨fun a b => by
      obtain ⟨x, rfl⟩ := hsurj a
      obtain ⟨y, rfl⟩ := hsurj b
      exact ((hexact x).2 (hbij.2 x)).trans ((hexact y).2 (hbij.2 y)).symm⟩
    have hpQp : IsLocalRing.maximalIdeal Rp ∈ associatedPrimes Rp Qp :=
      (maximalIdeal_mem_associatedPrimes_localized_iff p).mpr hpQ
    rw [associatedPrimes.eq_empty_of_subsingleton] at hpQp
    exact hpQp
  · have hNdepth : 1 ≤ Module.depth Rp (IsLocalRing.maximalIdeal Rp) Np := by
      rw [← not_lt, Order.lt_one_iff]
      exact fun hz => hdepth.2
        ((Module.depth_localized_eq_zero_iff ⟨p, hp⟩).1 hz)
    have hbound := (Module.min_depth_le_depth_of_exact (IsLocalRing.maximalIdeal Rp)
      hexact (LocalizedModule.map_injective p.primeCompl φ hinj) hsurj).2.1
    have hsub : (1 : ℕ∞) ≤
        Module.depth Rp (IsLocalRing.maximalIdeal Rp) Mp - 1 := by
      apply ENat.le_sub_of_add_le_left (by simp)
      norm_num
      exact hdepth.1
    have : (1 : ℕ∞) ≤ Module.depth Rp (IsLocalRing.maximalIdeal Rp) Qp :=
      le_trans (le_min hNdepth hsub) hbound
    simp [hQdepth] at this

/-- **Stacks Tag 0AV8.** A map from a finite module over a Noetherian ring is bijective if, at
every prime, it is bijective after localization or the localized source has depth at least two
and the prime is not associated to the target. -/
@[stacks 0AV8]
theorem bijective_of_bijective_localized_or_depth_two_and_notMem_associatedPrimes
    {R M N : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N)
    (h : ∀ (p : Ideal R) (_ : p.IsPrime),
      Function.Bijective (LocalizedModule.map p.primeCompl φ) ∨
        2 ≤ Module.depth (Localization.AtPrime p)
          (IsLocalRing.maximalIdeal (Localization.AtPrime p))
          (LocalizedModule p.primeCompl M) ∧ p ∉ associatedPrimes R N) :
    Function.Bijective φ := by
  have hinj : Function.Injective φ :=
    injective_of_bijective_localized_or_depth_two φ fun p hp => (h p hp).imp_right And.left
  refine ⟨hinj, fun y => ?_⟩
  let P : Submodule R N := LinearMap.range φ ⊔ Submodule.span R {y}
  have hrange : (LinearMap.range φ).FG := by
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map φ
  have hPfg : P.FG := hrange.sup (Submodule.fg_span_singleton y)
  let ψ : M →ₗ[R] P := φ.codRestrict P fun x =>
    show φ x ∈ LinearMap.range φ ⊔ Submodule.span R {y} from
      Submodule.mem_sup_left (LinearMap.mem_range_self φ x)
  have : Module.Finite R P := Module.Finite.iff_fg.mpr hPfg
  have hbij := bijective_of_local_depth_of_finite_target ψ fun p hp => by
    rcases h p hp with hloc | hdepth
    · left
      have hsubinj := LocalizedModule.map_injective p.primeCompl P.subtype P.injective_subtype
      have hmaps : LocalizedModule.map p.primeCompl φ =
          (LocalizedModule.map p.primeCompl P.subtype).comp
            (LocalizedModule.map p.primeCompl ψ) := by
        ext z
        induction z using LocalizedModule.induction_on with
        | _ m s => simp [ψ]
      refine ⟨fun x₁ x₂ hx => hloc.1 ?_, fun z => ?_⟩
      · apply_fun LocalizedModule.map p.primeCompl P.subtype at hx
        simpa [hmaps] using hx
      · obtain ⟨x, hx⟩ := hloc.2 ((LocalizedModule.map p.primeCompl P.subtype) z)
        refine ⟨x, hsubinj ?_⟩
        simpa [hmaps] using hx
    · right
      exact ⟨hdepth.1, fun hpP => hdepth.2
        (associatedPrimes.subset_of_injective P.injective_subtype hpP)⟩
  have hyP : y ∈ P := Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
  obtain ⟨x, hx⟩ := hbij.2 ⟨y, hyP⟩
  exact ⟨x, congr_arg Subtype.val hx⟩

/-! ### A reflexive `(S₂)` module over a ring which is not `(S₂)`

The subalgebra of `k[x, y]` generated by `1`, `y`, `x²`, `xy` and `x³` is a Noetherian domain
which does not satisfy Serre's condition `(S₂)`, while the ambient polynomial ring is a finite
reflexive `(S₂)` module over it. -/

open scoped Pointwise

/-! ### Coverage supplied by Mathlib

Mathlib's `Module.IsReflexive` is defined over a commutative semiring and an additive commutative
monoid, which is more general than the source's formulation over a domain; a linear map is an
isomorphism exactly when its underlying function is bijective, so the two agree. -/

add_to_stacks 0AUZ Module.IsReflexive
