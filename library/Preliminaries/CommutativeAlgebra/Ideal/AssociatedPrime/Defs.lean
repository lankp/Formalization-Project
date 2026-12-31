/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/AssociatedPrime/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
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
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Associated primes in the strict sense

An associated prime of `M` is here a prime of the form `Ann(m)`; Mathlib's `associatedPrimes` uses
the radical of the annihilator.  The two agree over a Noetherian ring.

## Main definitions

* `IsStrictlyAssociatedPrime`: a prime ideal that is the annihilator of an element of `M`.
* `strictlyAssociatedPrimes`: the set of these primes.

## Main results

* `strictlyAssociatedPrimes_eq_associatedPrimes`: over a Noetherian ring this is Mathlib's set.
* `mem_strictlyAssociatedPrimes_quotient_iff`: for an `R ⧸ I`-module `M`, a prime of `R ⧸ I` is
  associated to `M` if and only if its contraction to `R` is.
* `image_comap_strictlyAssociatedPrimes_quotient`: contraction maps `Ass_{R ⧸ I}(M)` onto
  `Ass_R(M)`.

## References

* [Stacks Project, Tag 00LA](https://stacks.math.columbia.edu/tag/00LA)
* [Stacks Project, Tag 05BY](https://stacks.math.columbia.edu/tag/05BY)
-/

@[expose] public section

variable (R : Type*) [CommRing R]
variable (M : Type*) [AddCommGroup M] [Module R M]

/-- A prime ideal of `R` is associated to `M` if it is the annihilator of an element of `M`. -/
@[stacks 00LA, sga "2 III 1.1" "Ass M clause"]
def IsStrictlyAssociatedPrime (p : Ideal R) : Prop :=
  p.IsPrime ∧ ∃ m : M, (⊥ : Submodule R M).colon (Submodule.span R {m}) = p

/-- The set of prime ideals of `R` associated to the `R`-module `M`. -/
def strictlyAssociatedPrimes : Set (Ideal R) :=
  {p : Ideal R | IsStrictlyAssociatedPrime R M p}

/-- An ideal lies in `strictlyAssociatedPrimes R M` if and only if it is prime and the annihilator
of an element. -/
@[simp]
theorem mem_strictlyAssociatedPrimes_iff {p : Ideal R} :
    p ∈ strictlyAssociatedPrimes R M ↔
      p.IsPrime ∧ ∃ m : M, (⊥ : Submodule R M).colon (Submodule.span R {m}) = p :=
  Iff.rfl

variable {R M} in
/-- A prime that is the annihilator of an element is associated in Mathlib's sense. -/
theorem IsStrictlyAssociatedPrime.isAssociatedPrime {p : Ideal R}
    (h : IsStrictlyAssociatedPrime R M p) : IsAssociatedPrime p M := by
  obtain ⟨hp, m, hm⟩ := h
  rw [Submodule.colon_span] at hm
  exact ⟨hp, m, by rw [hm, hp.radical]⟩

/-- Over a Noetherian ring, the primes that are the annihilator of an element are Mathlib's
associated primes. -/
theorem strictlyAssociatedPrimes_eq_associatedPrimes [IsNoetherianRing R] :
    strictlyAssociatedPrimes R M = associatedPrimes R M := by
  ext p
  rw [mem_strictlyAssociatedPrimes_iff, AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  simp only [Submodule.colon_span, eq_comm]

variable {R} (I : Ideal R) {M : Type*} [AddCommGroup M] [Module (R ⧸ I) M] [Module R M]
  [IsScalarTower R (R ⧸ I) M]

/-- For an `R ⧸ I`-module, the annihilator of an element over `R` is the contraction of that over
`R ⧸ I`. -/
theorem colon_bot_span_eq_comap (m : M) :
    (⊥ : Submodule R M).colon (Submodule.span R {m}) =
      ((⊥ : Submodule (R ⧸ I) M).colon (Submodule.span (R ⧸ I) {m})).comap (Ideal.Quotient.mk I) :=
        by
  ext r
  simp only [Submodule.colon_span, Ideal.mem_comap, Submodule.mem_colon_singleton,
    Submodule.mem_bot,
    ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]

/-- An associated prime over `R` of an `R ⧸ I`-module contains `I`. -/
theorem le_of_mem_strictlyAssociatedPrimes {p : Ideal R} (hp : p ∈ strictlyAssociatedPrimes R M) : I
    ≤ p := by
  obtain ⟨_, m, rfl⟩ := hp
  rw [colon_bot_span_eq_comap I]
  exact Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)

/-- A prime of `R ⧸ I` is associated to an `R ⧸ I`-module if and only if its contraction to `R` is.
-/ theorem mem_strictlyAssociatedPrimes_quotient_iff (p : Ideal (R ⧸ I)) :
    p ∈ strictlyAssociatedPrimes (R ⧸ I) M ↔ p.comap (Ideal.Quotient.mk I) ∈
      strictlyAssociatedPrimes R M := by
  have hsurj := Ideal.Quotient.mk_surjective (I := I)
  refine ⟨?_, fun ⟨hp, m, hm⟩ ↦ ?_⟩
  · rintro ⟨_, m, rfl⟩
    exact ⟨inferInstance, m, colon_bot_span_eq_comap I m⟩
  · have hI : RingHom.ker (Ideal.Quotient.mk I) ≤ p.comap (Ideal.Quotient.mk I) :=
      Ideal.ker_le_comap _
    exact ⟨Ideal.map_comap_of_surjective _ hsurj p ▸ Ideal.map_isPrime_of_surjective hsurj hI,
      m, Ideal.comap_injective_of_surjective _ hsurj ((colon_bot_span_eq_comap I m).symm.trans hm)⟩

/-- Contraction maps the associated primes of an `R ⧸ I`-module over `R ⧸ I` onto those over `R`. -/
@[stacks 05BY]
theorem image_comap_strictlyAssociatedPrimes_quotient :
    (fun p : Ideal (R ⧸ I) ↦ p.comap (Ideal.Quotient.mk I)) '' strictlyAssociatedPrimes (R ⧸ I) M =
      strictlyAssociatedPrimes R M := by
  ext q
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact (mem_strictlyAssociatedPrimes_quotient_iff I p).mp hp
  have hcomap : (q.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = q := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr (le_of_mem_strictlyAssociatedPrimes I hq)]
  exact ⟨_, (mem_strictlyAssociatedPrimes_quotient_iff I _).mpr (by rwa [hcomap]), hcomap⟩
