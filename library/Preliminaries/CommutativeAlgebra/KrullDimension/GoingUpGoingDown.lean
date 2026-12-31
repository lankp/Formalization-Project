/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/KrullDimension/GoingUpGoingDown.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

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
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Dimension and going down

## Main results

* `ringKrullDim_le_of_goingDown`: `dim R ≤ dim S` if `R → S` satisfies going down and
  `Spec S → Spec R` is surjective.
* `RingHom.IsIntegral.ringKrullDim_le_and_isClosed_comap`: if `S` is integral over `R`, then
  `dim S ≤ dim R` and closed points of `Spec S` map to closed points.

## References

* [Stacks Project, Tag 00OH](https://stacks.math.columbia.edu/tag/00OH)
* [Stacks Project, Tag 00OJ](https://stacks.math.columbia.edu/tag/00OJ)
-/

@[expose] public section

variable {R S : Type*} [CommRing R] [CommRing S]

open Order

/-- If for every chain in `α` there is a chain in `β` of at least the same length, then
`krullDim α ≤ krullDim β`. -/
theorem krullDim_le_of_chain_lift {α β : Type*} [Preorder α] [Preorder β]
    (H : ∀ l : LTSeries α, ∃ m : LTSeries β, l.length ≤ m.length) :
    krullDim α ≤ krullDim β := by
  rw [Order.krullDim, Order.krullDim]
  refine iSup_le fun l ↦ ?_
  obtain ⟨m, hm⟩ := H l
  exact le_iSup_of_le m (by exact_mod_cast hm)

/-- Contracting along `φ` detects strictness: if `Q ≤ Q'` have different contractions,
then `Q < Q'`. -/
private theorem lt_of_le_of_comap_ne (φ : R →+* S) {Q Q' : PrimeSpectrum S} (h : Q ≤ Q')
    (h' : PrimeSpectrum.comap φ Q ≠ PrimeSpectrum.comap φ Q') : Q < Q' :=
  lt_of_le_of_ne h fun e ↦ h' (congrArg _ e)

/-- Under going down and surjectivity of `Spec(S) → Spec(R)`, every chain of primes in `R` lifts to
a chain in `S` of the same length. -/
theorem chain_lift_goingDown (φ : R →+* S) (hdown : RingHom.GoingDown φ)
    (hsurj : Function.Surjective (PrimeSpectrum.comap φ))
    (l : LTSeries (PrimeSpectrum R)) :
    ∃ m : LTSeries (PrimeSpectrum S), l.length ≤ m.length := by
  classical
  set e := l.length with he
  -- motive: an LTSeries suffix of length e - i whose head lies over l i
  let motive : Fin (e + 1) → Prop := fun i ↦
    ∃ m : LTSeries (PrimeSpectrum S), m.length = e - (i : ℕ) ∧ PrimeSpectrum.comap φ m.head = l i
  have base : motive (Fin.last e) := by
    obtain ⟨q, hq⟩ := hsurj (l (Fin.last e))
    exact ⟨RelSeries.singleton _ q, by simp, by simpa using hq⟩
  have step : ∀ i : Fin e, motive i.succ → motive i.castSucc := by
    rintro i ⟨m, hmlen, hmhead⟩
    have hlt : l i.castSucc < l i.succ := l.step i
    obtain ⟨q', hq'prime, hq'le, hq'lies⟩ := hdown (l i.castSucc).asIdeal (l i.succ).asIdeal
      (l i.castSucc).isPrime (l i.succ).isPrime
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hlt.le) m.head.asIdeal m.head.isPrime
      (by rw [RingHom.LiesOver, ← PrimeSpectrum.comap_asIdeal, hmhead])
    have hQcomap : PrimeSpectrum.comap φ ⟨q', hq'prime⟩ = l i.castSucc :=
      PrimeSpectrum.ext hq'lies
    refine ⟨m.cons ⟨q', hq'prime⟩ (lt_of_le_of_comap_ne φ
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hq'le) ?_), ?_, ?_⟩
    · rw [hmhead, hQcomap]; exact hlt.ne
    · simp only [RelSeries.cons_length, hmlen]
      have : (i.castSucc : ℕ) + 1 = (i.succ : ℕ) := by simp
      lia
    · rw [RelSeries.head_cons]; exact hQcomap
  obtain ⟨m, hm, -⟩ := Fin.reverseInduction (motive := motive) base step 0
  exact ⟨m, by simpa using hm.ge⟩

/-- If `φ : R → S` satisfies going down and the induced map `Spec(S) → Spec(R)` is surjective, then
`dim(R) ≤ dim(S)`. -/
@[stacks 00OH, ega "IV 5.4.1" "(ii), special case"]
theorem ringKrullDim_le_of_goingDown (φ : R →+* S) (hdown : RingHom.GoingDown φ)
    (hsurj : Function.Surjective (PrimeSpectrum.comap φ)) :
    ringKrullDim R ≤ ringKrullDim S :=
  krullDim_le_of_chain_lift (chain_lift_goingDown φ hdown hsurj)

-- ===== merged from Sec112/Tag00OI =====

variable {R S : Type*} [CommRing R] [CommRing S]

-- ===== merged from Sec112/Tag00OJ =====

/-- **Stacks Tag 00OJ.** If `f : R → S` is a ring map making `S` integral over `R`,
then `ringKrullDim S ≤ ringKrullDim R` and every closed point of `Spec(S)` contracts
to a closed point of `Spec(R)`. -/
@[stacks 00OJ,
  ega "0 16.1.5" "dim(B) ≤ dim(A)",
  ega "IV 4.1.2" "(ii), special case",
  ega "IV 5.4.2" "Affine case",
  ega "IV 5.4.3" "dim(B) ≤ dim(A)",
  ega "IV 5.5.1" "special case",
  ega "IV 5.5.2" "special case",
  ega "IV 5.6.6" "special case"]
theorem RingHom.IsIntegral.ringKrullDim_le_and_isClosed_comap
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : f.IsIntegral) :
    ringKrullDim S ≤ ringKrullDim R ∧
    ∀ q : PrimeSpectrum S, IsClosed ({q} : Set (PrimeSpectrum S)) →
      IsClosed ({PrimeSpectrum.comap f q} : Set (PrimeSpectrum R)) := by
  let : Algebra R S := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  have halg : algebraMap R S = f := rfl
  constructor
  · -- (a) dimension inequality via strict monotonicity of the contraction map
    refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f) ?_
    intro p q hpq
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hpq ⊢
    rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal, ← halg]
    have := p.isPrime
    exact Ideal.IsIntegral.under_lt_under hpq
  · -- (b) closed points map to closed points (maximal contracts to maximal)
    intro q hq
    rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal] at hq ⊢
    rw [PrimeSpectrum.comap_asIdeal, ← halg]
    have := hq
    exact Ideal.isMaximal_under_of_isIntegral_of_isMaximal q.asIdeal
