/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/EvenVariableDividedPowers/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Fintype.Vector
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.DividedPowers.Basic
public import Preliminaries.DividedPowerAlgebra.AugmentationIdeal
public import Preliminaries.DividedPowerAlgebra.Extend.Existence
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Ideal.NatInt
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.DividedPowerAlgebra.Criteria
public import Preliminaries.DividedPowerAlgebra.Ring.Basic
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Mon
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
public import Mathlib.CategoryTheory.Limits.ConeCategory
public import Preliminaries.DividedPowerAlgebra.Polynomial.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariable

/-!
# Divided powers after adjoining an even variable

Let `A` be a strictly graded-commutative graded `R`-algebra with a divided power structure `γ`
on its positive even part, and let `d > 0` be even. The algebra `A⟨T⟩` obtained by adjoining a
divided-power variable of degree `d` is built in
`Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariable`. This file develops the
arithmetic of the coefficients occurring in the divided powers of `A⟨T⟩` and the coefficientwise
description of its positive even part.

## Main definitions

* `DividedPowers.TateResolution.dividedPowerMonomialCoefficient` — the natural number
  `(n i)! / (n! (i!)ⁿ)` occurring in `γₙ(T⁽ⁱ⁾)`.

## Main results

* `DividedPowers.TateResolution.dividedPowerMonomialCoefficient_eq_uniformBell` identifies the
  coefficient with Mathlib's `Nat.uniformBell`, and
  `DividedPowers.TateResolution.dividedPowerMonomialCoefficient_mul_factorial` is the
  integrality statement that makes the coefficient a natural number.
* `DividedPowers.TateResolution.EvenVariableAlgebra.monomialDividedPower_add` and
  `DividedPowers.TateResolution.EvenVariableAlgebra.monomialDividedPower_comp` are those two
  identities transported into `A⟨T⟩`: the divided-power binomial formula and the composition
  formula for a single divided-power monomial.
* `DividedPowers.TateResolution.EvenVariableAlgebra.mem_positiveEvenPart_iff` describes the
  positive even part of `A⟨T⟩` coefficientwise: the constant coefficient is positive even and
  every other coefficient is even.

## Implementation notes

The second half of this file opens the construction of the divided power structure on
`A⟨T⟩`, which is completed in
`Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableDividedPowers.Structure`: it
proves `DividedPowers.TateResolution.evenPart_pow_mem` and makes the even part of `A` a
commutative subalgebra, which together with the positive even part and `γ` is a divided power
ring in the sense of Tag 07GU. Those auxiliaries are private.

**Deviation from the source.** Tag 09PI states the rule `γₙ(T⁽ⁱ⁾) = T⁽ⁿⁱ⁾` for the divided
powers of the formal monomials. That printed rule contradicts the divided-power composition
axiom. Indeed `T⁽ⁱ⁾ = γᵢ(T)`, so the composition axiom
`γₙ(γᵢ(x)) = ((n i)! / (n! (i!)ⁿ)) γ_{n i}(x)` forces

```
γₙ(T⁽ⁱ⁾) = ((n i)! / (n! (i!)ⁿ)) · T⁽ⁿⁱ⁾,
```

whose coefficient is `1` only when `n ≤ 1` or `i ≤ 1`; already `γ₂(T⁽²⁾) = 3 T⁽⁴⁾`. The same
coefficients are missing from the source's displayed expansion
`γₙ(∑_{i>0} xᵢ T⁽ⁱ⁾) = ∑ ∏ xᵢ^{eᵢ} T^{(i eᵢ)}`. We formalize the axiom-consistent version
throughout, with the forced coefficient
`DividedPowers.TateResolution.dividedPowerMonomialCoefficient`, since the composition axiom is
load-bearing for every downstream use of the construction. The coefficient agrees with Mathlib's
`Nat.uniformBell` for positive `i`, which is also the coefficient already appearing in the
`dpow_dpow` field of
`DividedPowers.TateResolution.DividedPowerStructure`.

## References

* [Stacks Project, Tag 09PI](https://stacks.math.columbia.edu/tag/09PI)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

/-- The coefficient `(n i)! / (n! (i!)ⁿ)` forced on `γₙ(T⁽ⁱ⁾)` by the divided-power composition
axiom, in place of the source's printed coefficient `1`. -/
public abbrev dividedPowerMonomialCoefficient (n i : ℕ) : ℕ :=
  (n * i).factorial / (n.factorial * i.factorial ^ n)

/-- The forced coefficient `c(n, 1)` equals `1`. -/
@[simp] public theorem dividedPowerMonomialCoefficient_one_right (n : ℕ) :
    dividedPowerMonomialCoefficient n 1 = 1 := by
  simp only [dividedPowerMonomialCoefficient, mul_one, Nat.factorial_one, one_pow]
  exact Nat.div_self (Nat.factorial_pos n)

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

section PositiveEvenPart

variable {𝒜 : ℕ → Submodule R A}

namespace EvenVariableAlgebra

/-- A divided-power monomial of positive variable exponent and even coefficient lies in the
positive even part of `A⟨T⟩`, because the new variable has positive even degree. -/
public theorem monomial_mem_positiveEvenPart {d : ℕ} (hdeven : Even d) (hd : 0 < d)
    {i : ℕ} (hi : 0 < i) {a : A} (ha : a ∈ evenPart 𝒜) :
    monomial i a ∈ positiveEvenPart (grade 𝒜 d) := by
  obtain ⟨d₀, hdd⟩ := hdeven
  have hd₀ : 0 < d₀ := by omega
  have hik : i * d = 2 * (i * d₀) := by rw [hdd]; ring
  have hposk : 0 < i * d₀ := Nat.mul_pos hi hd₀
  induction ha using Submodule.iSup_induction' with
  | mem e a ha =>
      refine mem_positiveEvenPart_of_mem_grade (grade 𝒜 d) (d := e + i * d₀) (by omega) ?_
      have h2 := monomial_mem_grade 𝒜 d i (2 * e) ha
      rwa [show 2 * e + i * d = 2 * (e + i * d₀) from by omega] at h2
  | zero => simp
  | add a a' _ _ ih ih' =>
      rw [monomial_add]
      exact Submodule.add_mem _ ih ih'

end EvenVariableAlgebra

end PositiveEvenPart

section Structure

open scoped BigOperators

variable {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]

open EvenVariableAlgebra

private theorem one_mem_evenPart
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] : (1 : A) ∈ evenPart 𝒜 :=
  Submodule.mem_iSup_of_mem 0 (by simpa using SetLike.one_mem_graded 𝒜)

private theorem evenPart_mul_mem
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {x y : A} (hx : x ∈ evenPart 𝒜) (hy : y ∈ evenPart 𝒜) :
    x * y ∈ evenPart 𝒜 := by
  change x ∈ (⨆ d : ℕ, 𝒜 (2 * d)) at hx
  change y ∈ (⨆ d : ℕ, 𝒜 (2 * d)) at hy
  rw [Submodule.iSup_eq_span] at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨e, he⟩ := Set.mem_iUnion.mp hy
          exact Submodule.mem_iSup_of_mem (d + e) (by
            have hdeg : 2 * d + 2 * e = 2 * (d + e) := by omega
            simpa only [hdeg] using SetLike.mul_mem_graded hd he)
      | zero => simp
      | add y z hy hz ihy ihz =>
          simpa only [mul_add] using (evenPart 𝒜).add_mem ihy ihz
      | smul r y hy ih =>
          simpa only [mul_smul_comm] using (evenPart 𝒜).smul_mem r ih
  | zero => simp
  | add x z hx hz ihx ihz =>
      simpa only [add_mul] using (evenPart 𝒜).add_mem ihx ihz
  | smul r x hx ih =>
      simpa only [smul_mul_assoc] using (evenPart 𝒜).smul_mem r ih

/-- A power of an element of the even part of a graded algebra lies in the even part. -/
public theorem evenPart_pow_mem
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {x : A} (hx : x ∈ evenPart 𝒜) (n : ℕ) : x ^ n ∈ evenPart 𝒜 := by
  induction n with
  | zero => simpa using one_mem_evenPart 𝒜
  | succ n ih =>
      rw [pow_succ]
      exact evenPart_mul_mem 𝒜 ih hx

private def evenSubalgebra
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] : Subalgebra R A where
  carrier := evenPart 𝒜
  add_mem' := (evenPart 𝒜).add_mem
  mul_mem' := evenPart_mul_mem 𝒜
  algebraMap_mem' r := by
    change algebraMap R A r ∈ evenPart 𝒜
    rw [Algebra.algebraMap_eq_smul_one]
    exact (evenPart 𝒜).smul_mem r (one_mem_evenPart 𝒜)

private instance evenSubalgebraCommRing
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜] :
    CommRing (evenSubalgebra 𝒜) :=
  { (inferInstance : Ring (evenSubalgebra 𝒜)) with
    mul_comm := by
      intro x y
      apply Subtype.ext
      exact evenPart_mul_comm 𝒜 x.property (y : A) }

private def positiveEvenIdeal
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜] :
    Ideal (evenSubalgebra 𝒜) where
  carrier := {x | (x : A) ∈ positiveEvenPart 𝒜}
  zero_mem' := (positiveEvenPart 𝒜).zero_mem
  add_mem' := fun hx hy ↦ (positiveEvenPart 𝒜).add_mem hx hy
  smul_mem' := fun a _x hx ↦ evenPart_mul_positiveEvenPart 𝒜 a.property hx

private def baseDividedPowers
    (γ : DividedPowerStructure 𝒜) :
  DividedPowers (positiveEvenIdeal 𝒜) where
  dpow n x := ⟨γ.dpow n (x : A), by
    by_cases hx : (x : A) ∈ positiveEvenPart 𝒜
    · exact dpow_mem_evenPart 𝒜 γ n hx
    · rw [γ.dpow_null hx]
      exact (evenSubalgebra 𝒜).zero_mem⟩
  dpow_null {n x} hx := by
    apply Subtype.ext
    exact γ.dpow_null hx
  dpow_zero {x} hx := by
    apply Subtype.ext
    exact γ.dpow_zero hx
  dpow_one {x} hx := by
    apply Subtype.ext
    exact γ.dpow_one hx
  dpow_mem {n x} hn hx := by
    change γ.dpow n (x : A) ∈ positiveEvenPart 𝒜
    exact γ.dpow_mem hn hx
  dpow_add {n} {x y} hx hy := by
    apply Subtype.ext
    change γ.dpow n ((x : A) + (y : A)) = _
    simpa using γ.dpow_add hx
      hy
  dpow_mul {n} {a x} hx := by
    apply Subtype.ext
    change γ.dpow n ((a : A) * (x : A)) = _
    by_cases hn : n = 0
    · subst n
      have hx' : (x : A) ∈ positiveEvenPart 𝒜 := hx
      have hax : (a : A) * (x : A) ∈ positiveEvenPart 𝒜 :=
        evenPart_mul_positiveEvenPart 𝒜 a.property hx'
      simp [γ.dpow_zero hx', γ.dpow_zero hax]
    · simpa [Algebra.smul_def] using
        γ.dpow_mul_even hn a.property hx
  mul_dpow {m n} {x} hx := by
    apply Subtype.ext
    change γ.dpow m (x : A) * γ.dpow n (x : A) = _
    simpa using γ.dpow_mul hx
  dpow_comp {m n x} hn hx := by
    -- `uniformBell m n` is the factorial quotient in the graded definition.
    have hcoeff : Nat.uniformBell m n = (m * n).factorial /
        (n.factorial ^ m * m.factorial) := by
      exact Nat.uniformBell_eq_div m hn
    by_cases hm : m = 0
    · subst m
      apply Subtype.ext
      change γ.dpow 0 (γ.dpow n (x : A)) = _
      have hx' : (x : A) ∈ positiveEvenPart 𝒜 := hx
      have hinner : γ.dpow n (x : A) ∈ positiveEvenPart 𝒜 := γ.dpow_mem hn hx'
      simp [γ.dpow_zero hx', γ.dpow_zero hinner, Nat.uniformBell_zero_left]
    · rw [hcoeff]
      apply Subtype.ext
      change γ.dpow m (γ.dpow n (x : A)) = _
      simpa [mul_comm, mul_left_comm, mul_assoc] using
      γ.dpow_dpow (m := n) (n := m) hn hm
          hx

end Structure

end DividedPowers.TateResolution
