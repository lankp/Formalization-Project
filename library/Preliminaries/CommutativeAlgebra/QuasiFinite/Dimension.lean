/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/QuasiFinite/Dimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.Height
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
# Heights of primes in a quasi-finite algebra

## Main results

* `Ideal.height_le_height_of_liesOver_of_quasiFiniteAt`: if `S` is quasi-finite over `R` at a prime
  `𝔮` over `𝔭`, then `ht(𝔮) ≤ ht(𝔭)`.

## References

* [Stacks Project, Tag 00PL](https://stacks.math.columbia.edu/tag/00PL)
* [Stacks Project, Tag 00QF](https://stacks.math.columbia.edu/tag/00QF)
-/

@[expose] public section

namespace DCAG.QuasiFinite.HeightBound

/-- The height of a point of `Set.Iic a` is its height in the ambient preorder: the lower set of
elements at most `a` contains every chain below such a point, so restricting to it loses no
chains. -/
private lemma height_coe_Iic {α : Type*} [Preorder α] {a : α} (x : Set.Iic a) :
    Order.height (x : α) = Order.height x :=
  (Order.height_eq_of_strictMono _ (Subtype.strictMono_coe _)
    (fun a' b hb => ⟨⟨b, hb.le.trans a'.2⟩, hb, rfl⟩) x).symm

/-- A map that is strictly monotone on `Set.Iic a` does not decrease the height of `a`: only
chains below `a` bound `Order.height a`, so `Order.height_le_height_apply_of_strictMono` needs
strict monotonicity nowhere else. -/
private lemma height_le_height_apply_of_strictMonoOn_Iic {α β : Type*} [Preorder α] [Preorder β]
    (f : α → β) {a : α} (hf : StrictMonoOn f (Set.Iic a)) :
    Order.height a ≤ Order.height (f a) :=
  (height_coe_Iic (⟨a, Set.self_mem_Iic⟩ : Set.Iic a)).trans_le
    (Order.height_le_height_apply_of_strictMono (fun x : Set.Iic a => f x)
      (fun x y h => hf x.2 y.2 h) _)

/-- Contraction of primes is strictly monotone below a prime `Q` at which `R → S` is quasi-finite:
it is monotone, and `P` is determined by `Q` once the two contractions agree, because the fibres
of a quasi-finite map are discrete. -/
private lemma under_lt_under_of_lt {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {P Q : Ideal S} [P.IsPrime] [Q.IsPrime] [Algebra.QuasiFiniteAt R Q] (h : P < Q) :
    Ideal.under R P < Ideal.under R Q :=
  lt_of_le_of_ne (Ideal.comap_mono h.le) fun he =>
    h.ne (Algebra.QuasiFiniteAt.eq_of_le_of_under_eq h.le he)

/-- The content of Stacks 00QF: a prime at which `R → S` is quasi-finite has height at most that
of its contraction to `R`. Contraction is strictly monotone on the primes at most `Q`, hence does
not decrease the height of `Q`. -/
private lemma height_le_height_under_of_quasiFiniteAt {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (Q : Ideal S) [Q.IsPrime] [Algebra.QuasiFiniteAt R Q] :
    Q.height ≤ (Q.under R).height := by
  have hmono : StrictMonoOn (PrimeSpectrum.comap (algebraMap R S))
      (Set.Iic (⟨Q, ‹Q.IsPrime›⟩ : PrimeSpectrum S)) := fun _ _ y hy h =>
    have : Algebra.QuasiFiniteAt R y.asIdeal := Algebra.QuasiFiniteAt.of_le (Q := Q) hy
    under_lt_under_of_lt h
  simpa [← PrimeSpectrum.height_eq_orderHeight] using
    height_le_height_apply_of_strictMonoOn_Iic _ hmono

/-- **Stacks 00QF.** Let `R → S` be a ring map, let `𝔮` be a prime of `S` lying over the prime
`𝔭` of `R`, and assume `R → S` is quasi-finite at `𝔮`. Then `dim(S_𝔮) = 𝔮.height` is at most
`dim(R_𝔭) = 𝔭.height`. The source's finite type hypothesis is not needed. -/
@[stacks 00QF "`dim(S_𝔮)` and `dim(R_𝔭)` are `𝔮.height` and `𝔭.height`, model-independently by
`IsLocalization.AtPrime.ringKrullDim_eq_height`; quasi-finiteness at `𝔮` (Definition 00PL) is
`Algebra.QuasiFiniteAt R 𝔮`, which the source's finite type hypothesis identifies with the
source's notion by `Algebra.quasiFiniteAt_iff_isOpen_singleton_fiber`, and which the conclusion
needs without it."]
public theorem _root_.Ideal.height_le_height_of_liesOver_of_quasiFiniteAt {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (𝔭 : Ideal R) (𝔮 : Ideal S) [𝔭.IsPrime] [𝔮.IsPrime]
    [𝔮.LiesOver 𝔭] [Algebra.QuasiFiniteAt R 𝔮] : 𝔮.height ≤ 𝔭.height := by
  obtain rfl : 𝔭 = 𝔮.under R := Ideal.LiesOver.over
  exact height_le_height_under_of_quasiFiniteAt 𝔮

end DCAG.QuasiFinite.HeightBound

@[expose] public section

end
