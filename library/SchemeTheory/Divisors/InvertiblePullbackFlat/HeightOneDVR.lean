/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertiblePullbackFlat/HeightOneDVR.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
public import Mathlib.RingTheory.PicardGroup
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
public import Preliminaries.CommutativeAlgebra.Ideal.SymbolicPower
public import SchemeTheory.Divisors.InvertiblePullbackFlat.NormalDomain
import Preliminaries.Tags.StacksAttribute

/-!
# The discrete valuation rings at the height-one primes over a principal ideal

The affine step in the proof of Stacks Tag 0BD7 chooses the minimal primes
`𝔭₁, …, 𝔭ₙ` over an element `r r'` of a Noetherian normal domain `R`, and reads valuations in
the local rings `R_{𝔭ᵢ}` and in the local rings `A_{𝔮ᵢ}` of the faithfully flat `R`-algebra `A`
at `𝔮ᵢ = 𝔭ᵢ A`. This file produces those two families of discrete valuation rings.

Downstairs this is the source's appeal to Algebra, Lemmas 00KV and 031S: Krull's principal ideal
theorem pins the height of a minimal prime over a nonzero principal ideal at `1`, and a
localization of a Noetherian normal domain is again a Noetherian normal domain, so item (5) of
Tag 00PD — a Noetherian local normal domain of Krull dimension one is a discrete valuation
ring — applies. Taking that route through item (5) rather than through regularity means Serre's
criterion (Tag 031S) is not needed at all; the height bound and normality suffice.

Upstairs this is the source's appeal to Algebra, Lemma 00PD together with its remark that
`R_{𝔭ᵢ} → A_{𝔮ᵢ}` has ramification index `1`. Faithful flatness gives
`(𝔭 A).comap = 𝔭`, hence a comparison map `R_𝔭 → A_{𝔭A}` of local rings, injective because `A`
is a domain; and the maximal ideal of `A_{𝔭A}` is the extension of the maximal ideal of `R_𝔭`
along it, which is the hypothesis of `isDiscreteValuationRing_of_maximalIdeal_eq_map`. The
unramifiedness the source records is then
`IsDiscreteValuationRing.addVal_algebraMap maximalIdeal_map_localizationAtPrimeMap`, with the
algebra structure `Ideal.localizationAtPrimeAlgebra`.

## Main results

* `Ideal.height_eq_one_of_mem_minimalPrimes_span_singleton`: a prime minimal over a nonzero
  principal ideal of a Noetherian domain has height one.
* `isDiscreteValuationRing_localizationAtPrime_of_height_eq_one`: the localization of a
  Noetherian normal domain at a prime of height one is a discrete valuation ring.

## Implementation notes

The exponents of `Ideal.finsetInf_symbolicPower_eq_span_singleton` are not given as valuations
but by the two conditions `f ∈ 𝔭ᵢ^(eᵢ)` and `f ∉ 𝔭ᵢ^(eᵢ + 1)`, which say the same thing by
`mem_symbolicPower_iff_le_addVal` and need no discrete valuation ring structure in the statement;
`Ideal.exists_mem_symbolicPower_and_notMem_symbolicPower` produces the exponent.

`Ideal.height_eq_one_of_mem_minimalPrimes_span_singleton` is a corollary of two Mathlib lemmas,
`Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes` and
`Ideal.height_eq_zero_iff_eq_bot`. The same statement is already proved in this repository, but
as a `private` theorem in `StacksFrontier/RingTheory/Ideal/PrincipalRadical/Basic.lean`, so it is
not reachable from here; that copy should be made public and this one deleted.

## References

* [Stacks Project, Tag 0BD7](https://stacks.math.columbia.edu/tag/0BD7)
* [Stacks Project, Tag 00KV](https://stacks.math.columbia.edu/tag/00KV)
* [Stacks Project, Tag 00PD](https://stacks.math.columbia.edu/tag/00PD)
* [Stacks Project, Tag 031T](https://stacks.math.columbia.edu/tag/031T)
-/

@[expose] public section

universe u

open IsLocalRing

namespace Ideal

/-- A prime minimal over a nonzero principal ideal of a Noetherian domain has height one: at most
one by Krull's principal ideal theorem, and at least one because it is nonzero. This is item (2)
of Stacks Tag 00KV in the form the affine step of Tag 0BD7 uses it. -/
@[ega "0 16.3.2" "special case", ega "IV 5.2.5" "more general"]
theorem height_eq_one_of_mem_minimalPrimes_span_singleton
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] {f : R} (hf : f ≠ 0)
    {p : Ideal R} (hp : p ∈ (Ideal.span {f}).minimalPrimes) : p.height = 1 := by
  have hprime : p.IsPrime := hp.isPrime
  refine le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {f}) p hp) ?_
  rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
  intro hbot
  exact hf (by simpa [hbot] using hp.1.2 (Ideal.mem_span_singleton_self f))

end Ideal

/-- The localization of a Noetherian normal domain at a prime of height one is a discrete
valuation ring. The localization is again Noetherian, local, a domain and integrally closed, and
its Krull dimension is the height of the prime, so item (5) of Stacks Tag 00PD applies. -/
theorem isDiscreteValuationRing_localizationAtPrime_of_height_eq_one
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (p : Ideal R) [p.IsPrime] (hp : p.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime p) := by
  have hic : IsIntegrallyClosed (Localization.AtPrime p) :=
    isIntegrallyClosed_of_isLocalization (Localization.AtPrime p) p.primeCompl
      p.primeCompl_le_nonZeroDivisors
  have hdim : ringKrullDim (Localization.AtPrime p) = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p), hp]
    rfl
  have hpack : IsNoetherianRing (Localization.AtPrime p) ∧ IsLocalRing (Localization.AtPrime p) ∧
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) ∧
      ringKrullDim (Localization.AtPrime p) = 1 :=
    ⟨inferInstance, inferInstance, inferInstance, hic, hdim⟩
  obtain ⟨_, hdvr⟩ := ((isDiscreteValuationRing_tfae (Localization.AtPrime p)).out 5 1).mp hpack
  exact hdvr

section SymbolicPowers

namespace Ideal

/-- A prime of height one containing a nonzero element `f` of a Noetherian domain is one of the
minimal primes over `(f)`: it contains such a minimal prime, which already has height one, so the
two coincide. -/
theorem mem_minimalPrimes_span_singleton_of_height_eq_one
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] {f : R} (hf : f ≠ 0)
    {p : Ideal R} [p.IsPrime] (hfp : f ∈ p) (hp : p.height = 1) :
    p ∈ (Ideal.span {f}).minimalPrimes := by
  obtain ⟨q, hq, hqp⟩ :=
    Ideal.exists_minimalPrimes_le (I := Ideal.span {f}) (J := p)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfp))
  have := hq.isPrime
  have hq1 : q.height = 1 := Ideal.height_eq_one_of_mem_minimalPrimes_span_singleton hf hq
  have : q.FiniteHeight := q.finiteHeight_iff.mpr (Or.inr (by simp [hq1]))
  have hqe : q = p := Ideal.eq_of_le_of_height_le q hqp (by rw [hp, hq1])
  exact hqe ▸ hq

end Ideal

end SymbolicPowers

end
