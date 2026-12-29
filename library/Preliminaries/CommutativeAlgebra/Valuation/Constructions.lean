/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Valuation/Constructions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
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
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quotients and composites of valuation rings

Let `A'` be a valuation subring of a field `L` with residue field `K`, and `A` a valuation subring
of `K`.

## Main definitions

* `residueValuationSubring`: the preimage of `A` in `A'`, as a subring of `L`.
* `residueValuationSubring'`: the same as a valuation subring.

## Main results

* `valuationRing_quotient_of_prime`: the quotient of a valuation ring by a prime is a valuation
  ring.
* `residueValuationSubring_mem_or_inv_mem`: the preimage of `A` contains `x` or `x⁻¹` for every
  `x ∈ L`.

## References

* [Stacks Project, Tag 088Y](https://stacks.math.columbia.edu/tag/088Y)
* [Stacks Project, Tag 088Z](https://stacks.math.columbia.edu/tag/088Z)
-/

@[expose] public section

variable {A : Type*} [CommRing A] [IsDomain A] [ValuationRing A]

/-- A surjective ring homomorphism from a valuation ring onto an integral domain has a
valuation ring as target. -/
private theorem valuationRing_of_surjective {B : Type*} [CommRing B] [IsDomain B]
    (f : A →+* B) (hf : Function.Surjective f) : ValuationRing B :=
  Function.Surjective.valuationRing f hf

/-- For any prime ideal `p ⊆ A`, the quotient ring `A ⧸ p` is a valuation ring. -/
@[stacks 088Y]
theorem valuationRing_quotient_of_prime (𝔭 : Ideal A) [𝔭.IsPrime] :
    ValuationRing (A ⧸ 𝔭) :=
  valuationRing_of_surjective (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective

end

@[expose] public section

variable {L : Type*} [Field L]

/-- The subring `C = { λ ∈ A' | res λ ∈ A }` of `L`: the image, under the inclusion
`A' ↪ L`, of the preimage of `A` (a subring of the residue field `K` of `A'`) under
the residue map `res : A' →+* K`. -/
noncomputable def residueValuationSubring (A' : ValuationSubring L)
    (A : ValuationSubring (IsLocalRing.ResidueField A')) : Subring L :=
  ((A.toSubring).comap (IsLocalRing.residue A')).map A'.subtype

/-- Membership in `C`: an `x : L` lies in `residueValuationSubring A' A` exactly when
`x ∈ A'` and the residue of `x` lies in `A`. -/
@[simp]
theorem mem_residueValuationSubring {A' : ValuationSubring L}
    {A : ValuationSubring (IsLocalRing.ResidueField A')} {x : L} :
    x ∈ residueValuationSubring A' A ↔ ∃ h : x ∈ A', IsLocalRing.residue A' ⟨x, h⟩ ∈ A := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, by simpa using hy⟩
  · rintro ⟨h, hr⟩
    exact ⟨⟨x, h⟩, hr, rfl⟩

/-- The valuation criterion `x ∈ C ∨ x⁻¹ ∈ C` in the case `x ∈ A'`. -/
private theorem mem_or_inv_mem_residueValuationSubring_of_mem (A' : ValuationSubring L)
    (A : ValuationSubring (IsLocalRing.ResidueField A')) (x : L) (hx : x ∈ A') :
    x ∈ residueValuationSubring A' A ∨ x⁻¹ ∈ residueValuationSubring A' A := by
  set a : A' := ⟨x, hx⟩
  set r := IsLocalRing.residue A' a with hr
  rcases A.mem_or_inv_mem r with hmem | hmem
  · exact Or.inl (mem_residueValuationSubring.mpr ⟨hx, hmem⟩)
  by_cases hr0 : r = 0
  · exact Or.inl (mem_residueValuationSubring.mpr ⟨hx, show r ∈ A from hr0 ▸ A.zero_mem⟩)
  right
  have hu : IsUnit a :=
    IsLocalRing.notMem_maximalIdeal.mp (by rwa [← IsLocalRing.residue_eq_zero_iff])
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  have hval : x * (b : L) = 1 := by simpa using congrArg Subtype.val hb
  have hxinv : x⁻¹ = (b : L) := inv_eq_of_mul_eq_one_right hval
  have hres : IsLocalRing.residue A' b = r⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [mul_comm, hr, ← map_mul, hb, map_one])
  have heq : (⟨x⁻¹, hxinv ▸ b.property⟩ : A') = b := Subtype.ext hxinv
  exact mem_residueValuationSubring.mpr ⟨hxinv ▸ b.property, by rw [heq, hres]; exact hmem⟩

/-- **Stacks Tag 088Z.** `C` satisfies the valuation criterion of tag 052K: for every
`x : L`, either `x ∈ C` or `x⁻¹ ∈ C`. Via `ValuationSubring.ofSubring` this says exactly
that `C` is a valuation ring with fraction field `L`. -/
@[stacks 088Z]
theorem residueValuationSubring_mem_or_inv_mem (A' : ValuationSubring L)
    (A : ValuationSubring (IsLocalRing.ResidueField A')) (x : L) :
    x ∈ residueValuationSubring A' A ∨ x⁻¹ ∈ residueValuationSubring A' A := by
  rcases A'.mem_or_inv_mem x with h | h
  · exact mem_or_inv_mem_residueValuationSubring_of_mem A' A x h
  · simpa only [inv_inv, or_comm] using mem_or_inv_mem_residueValuationSubring_of_mem A' A x⁻¹ h

/-- The subring `C` packaged as a `ValuationSubring L`. -/
noncomputable def residueValuationSubring' (A' : ValuationSubring L)
    (A : ValuationSubring (IsLocalRing.ResidueField A')) : ValuationSubring L :=
  ValuationSubring.ofSubring (residueValuationSubring A' A)
    (residueValuationSubring_mem_or_inv_mem A' A)

/-- The underlying subring of `residueValuationSubring' A' A` is `residueValuationSubring A' A`. -/
@[simp]
theorem residueValuationSubring'_toSubring (A' : ValuationSubring L)
    (A : ValuationSubring (IsLocalRing.ResidueField A')) :
    (residueValuationSubring' A' A).toSubring = residueValuationSubring A' A :=
  rfl

end
