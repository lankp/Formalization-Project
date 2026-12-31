/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DiscreteValuationRing/RamificationIndex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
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
public import Mathlib.RingTheory.Localization.AtPrime.Extension
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.Over.HeightOne
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.DominatingDimOne
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.IntermediateRingNoetherian
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The ramification index of an extension of discrete valuation rings

Let `A → B` be an injective local homomorphism of discrete valuation rings.  The ramification index
is the integer `e ≥ 1` with `m_A B = m_B ^ e`.

## Main definitions

* `DCAG.DiscreteValuationRing.Ramification.ramificationIdx`: the ramification index of local rings.

## Main results

* `DCAG.DiscreteValuationRing.Ramification.addVal_algebraMap_eq_ramificationIdx`: the valuation in
  `B` of a uniformizer of `A` is the ramification index.
* `DCAG.DiscreteValuationRing.Ramification.one_le_ramificationIdx`: the ramification index is at
  least `1`.
-/

@[expose] public section

namespace DCAG.DiscreteValuationRing.Ramification

/-- The ramification index of `B` over `A`: the ramification index of the maximal ideal of `B`
over the maximal ideal of `A`. -/
@[sga "7 VIII 7.3.5"]
noncomputable def ramificationIdx (A B : Type*)
    [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] [Algebra A B] : ℕ :=
  Ideal.ramificationIdx' (IsLocalRing.maximalIdeal A) (IsLocalRing.maximalIdeal B)

/-- The ramification index of `B` over `A` is the ramification index of the maximal ideal of `A`
in the maximal ideal of `B`. -/
theorem ramificationIdx_def (A B : Type*) [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    [Algebra A B] : ramificationIdx A B =
      Ideal.ramificationIdx' (IsLocalRing.maximalIdeal A) (IsLocalRing.maximalIdeal B) := rfl

/-- For an extension of discrete valuation rings `A → B` and any uniformizer `π_A` of `A`, the
`B`-valuation of the image of `π_A` equals the ramification index of `B` over `A`. -/
theorem addVal_algebraMap_eq_ramificationIdx (A B : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
    [FaithfulSMul A B] (πA : A) (hπA : Irreducible πA) :
    IsDiscreteValuationRing.addVal B (algebraMap A B πA) = (ramificationIdx A B : ℕ∞) := by
  rw [ramificationIdx_def]
  set f := algebraMap A B
  obtain ⟨πB, hπB⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨n, u, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hπA.ne_zero) hπB
  have hval : IsDiscreteValuationRing.addVal B (f πA) = (n : ℕ∞) :=
    IsDiscreteValuationRing.addVal_def (f πA) u hπB n hn
  rw [hval]
  congr 1
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer πA).mp hπA,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer πB).mp hπB]
  symm
  apply Ideal.ramificationIdx'_spec <;>
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow,
      Ideal.span_singleton_le_span_singleton]
  · exact hn ▸ Dvd.intro_left _ rfl
  · intro hdvd
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hval, hπB.addVal_pow] at hdvd
    exact n.not_succ_le_self (by exact_mod_cast hdvd)

/-- The ramification index of an extension of discrete valuation rings is at least `1`. -/
theorem one_le_ramificationIdx (A B : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B] [FaithfulSMul A B]
    [IsLocalHom (algebraMap A B)] : 1 ≤ ramificationIdx A B := by
  obtain ⟨πA, hπA⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hne : IsDiscreteValuationRing.addVal B (algebraMap A B πA) ≠ 0 := fun h0 ↦
    hπA.not_isUnit (isUnit_of_map_unit _ πA (IsDiscreteValuationRing.addVal_eq_zero_iff.mp h0))
  rw [addVal_algebraMap_eq_ramificationIdx A B πA hπA] at hne
  exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hne)

end DCAG.DiscreteValuationRing.Ramification
