/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/AssociatedPrime/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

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
public import Mathlib.RingTheory.Support
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Associated primes

An associated prime of `M` is here a prime of the form `Ann(m)`; Mathlib's `associatedPrimes` uses
the radical of the annihilator.

## Main definitions

* `IsAssociatedPrimeStacks`: a prime ideal that is the annihilator of an element of `M`.
* `assStacks`: the set of these primes.
* `DCAG.AssociatedPrimes.assPrimes`: the same set.

## Main results

* `DCAG.AssociatedPrimes.mem_assPrimes_quotient_iff_comap_mem_assPrimes`: for an ideal `I ⊆ R` and
  an `R ⧸ I`-module `M`, a prime of `R ⧸ I` is associated to `M` if and only if its contraction to
  `R` is.
* `DCAG.AssociatedPrimes.image_comap_assPrimes_quotient`: contraction maps `Ass_{R ⧸ I}(M)` onto
  `Ass_R(M)`.

## References

* [Stacks Project, Tag 00LA](https://stacks.math.columbia.edu/tag/00LA)
* [Stacks Project, Tag 05BY](https://stacks.math.columbia.edu/tag/05BY)
-/

@[expose] public section

-- Stacks tag 00LA: https://stacks.math.columbia.edu/tag/00LA

variable (R : Type*) [CommRing R]
variable (M : Type*) [AddCommGroup M] [Module R M]

/-- **Stacks 00LA**.
A prime ideal `p` of `R` is associated to the `R`-module `M` when it is the
annihilator of a single element of `M`. -/
@[stacks 00LA, sga "2 III 1.1" "Ass M clause"]
def IsAssociatedPrimeStacks (p : Ideal R) : Prop :=
  p.IsPrime ∧ ∃ m : M, (⊥ : Submodule R M).colon (Submodule.span R {m}) = p

/-- The set of prime ideals of `R` associated to the `R`-module `M`. -/
def assStacks : Set (Ideal R) :=
  {p : Ideal R | IsAssociatedPrimeStacks R M p}

/-- An ideal lies in `assStacks R M` iff it is prime and is the annihilator of
some element of `M`. -/
@[simp]
theorem mem_assStacks_iff {p : Ideal R} :
    p ∈ assStacks R M ↔
      p.IsPrime ∧ ∃ m : M, (⊥ : Submodule R M).colon (Submodule.span R {m}) = p :=
  Iff.rfl

-- ===== merged from DCAG.Ch10.Sec63.Tag0586 =====

@[expose] public section

-- ===== merged from DCAG.Ch10.Sec63.Tag05BY =====

@[expose] public section

open Submodule

namespace DCAG.AssociatedPrimes

/-- The set of associated primes of `M`, in the classical sense `p = Ann_R(m)`. -/
def assPrimes (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] :
    Set (Ideal R) :=
  { p : Ideal R | p.IsPrime ∧ ∃ m : M, Ideal.torsionOf R M m = p }

/-- Membership characterization of the set of associated primes. -/
@[simp]
theorem mem_assPrimes_iff {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {p : Ideal R} : p ∈ assPrimes R M ↔ p.IsPrime ∧ ∃ m : M, Ideal.torsionOf R M m = p := Iff.rfl

variable {R : Type*} [CommRing R] (I : Ideal R)
variable {M : Type*} [AddCommGroup M] [Module (R ⧸ I) M] [Module R M]
  [IsScalarTower R (R ⧸ I) M]

/-- The annihilator over `R` is the contraction of the annihilator over `R ⧸ I`:
`Ann_R(m) = π⁻¹(Ann_{R ⧸ I}(m))`, since `r` acts on `M` through its class `π r`. -/
theorem torsionOf_eq_comap (m : M) :
    Ideal.torsionOf R M m = (Ideal.torsionOf (R ⧸ I) M m).comap (Ideal.Quotient.mk I) := by
  ext r
  rw [Ideal.mem_comap, Ideal.mem_torsionOf_iff, Ideal.mem_torsionOf_iff,
    ← IsScalarTower.algebraMap_smul (R ⧸ I) r m, Ideal.Quotient.algebraMap_eq]

/-- Every associated prime of `M` over `R` contains `I`, because `I` annihilates `M`. -/
theorem ideal_le_of_mem_assPrimes {p : Ideal R} (hp : p ∈ assPrimes R M) : I ≤ p := by
  obtain ⟨_, m, rfl⟩ := hp
  intro i hi
  rw [Ideal.mem_torsionOf_iff, ← IsScalarTower.algebraMap_smul (R ⧸ I) i m,
    Ideal.Quotient.algebraMap_eq, (Ideal.Quotient.eq_zero_iff_mem).mpr hi, zero_smul]

/-- For an ideal `p̄` of `R ⧸ I`, one has `p̄ ∈ Ass_{R ⧸ I}(M) ↔ π⁻¹(p̄) ∈ Ass_R(M)`. -/
theorem mem_assPrimes_quotient_iff_comap_mem_assPrimes (p : Ideal (R ⧸ I)) :
    p ∈ assPrimes (R ⧸ I) M ↔ p.comap (Ideal.Quotient.mk I) ∈ assPrimes R M := by
  have hsurj := Ideal.Quotient.mk_surjective (I := I)
  refine ⟨?_, fun ⟨hp, m, hm⟩ => ?_⟩
  · rintro ⟨_, m, rfl⟩
    exact ⟨inferInstance, m, torsionOf_eq_comap I m⟩
  · have hI : RingHom.ker (Ideal.Quotient.mk I) ≤ p.comap (Ideal.Quotient.mk I) :=
      Ideal.mk_ker.le.trans (ideal_le_of_mem_assPrimes I ⟨hp, m, hm⟩)
    exact ⟨Ideal.map_comap_of_surjective _ hsurj p ▸ Ideal.map_isPrime_of_surjective hsurj hI,
      m, Ideal.comap_injective_of_surjective _ hsurj ((torsionOf_eq_comap I m).symm.trans hm)⟩

/-- **Stacks Tag 05BY.** Contraction along `π : R → R ⧸ I` carries the associated primes
of `M` over `R ⧸ I` onto the associated primes of `M` over `R`. -/
@[stacks 05BY]
theorem image_comap_assPrimes_quotient :
    (fun p : Ideal (R ⧸ I) => p.comap (Ideal.Quotient.mk I)) '' assPrimes (R ⧸ I) M =
      assPrimes R M := by
  ext q
  refine ⟨?_, fun hq => ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact (mem_assPrimes_quotient_iff_comap_mem_assPrimes I p).mp hp
  have hcomap : (q.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = q := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr (ideal_le_of_mem_assPrimes I hq)]
  exact ⟨_, (mem_assPrimes_quotient_iff_comap_mem_assPrimes I _).mpr (by rwa [hcomap]), hcomap⟩

end DCAG.AssociatedPrimes

-- ===== merged from DCAG.Ch10.Sec66.Tag0589 =====

@[expose] public section
