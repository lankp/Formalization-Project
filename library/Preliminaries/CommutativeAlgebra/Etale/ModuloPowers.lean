/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Etale/ModuloPowers.lean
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
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.Unramified.LocalStructure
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init

/-!
# Étale local homomorphisms modulo powers of a principal ideal

Let `R → S` be an étale local homomorphism of local rings with the same residue field.

## Main results

* `DCAG.Etale.PrincipalPowerIso.exists_sub_mem_maximalIdeal_of_surjective_residueFieldMap`: if
  `A → B` is surjective on residue fields, every element of `B` is congruent to the image of an
  element of `A` modulo the maximal ideal.

## References

* [Stacks Project, Tag 0GSD](https://stacks.math.columbia.edu/tag/0GSD)
* [Lindel], the Lemma on page 321.
* [KC], Lemma 4.1.5.
-/

@[expose] public section

universe u v w

open Polynomial IsLocalRing

namespace DCAG.Etale.PrincipalPowerIso

section Newton

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]

/-- **Every element of a local ring is congruent modulo the maximal ideal to one in the image of
a ring homomorphism whose composite with the residue map is surjective.**

Only the target need be local, and the homomorphism need not be local: the hypothesis is
surjectivity of `residue B ∘ F` itself, which is what the proof uses. -/
public theorem exists_sub_mem_maximalIdeal_of_surjective_residue_comp {A B : Type*}
    [CommRing A] [CommRing B] [IsLocalRing B] (F : A →+* B)
    (hres : Function.Surjective ((residue B).comp F)) (b : B) :
    ∃ a : A, b - F a ∈ maximalIdeal B := by
  obtain ⟨a, ha⟩ := hres (residue B b)
  exact ⟨a, Ideal.Quotient.eq.1 ha.symm⟩

/-- **Surjectivity of the residue field extension says that every element of `B` is congruent
modulo `m_B` to the image of an element of `A`.** The hypothesis of
`DCAG.Etale.PrincipalPowerIso.exists_sub_mem_maximalIdeal_of_surjective_residue_comp` in the
form it is usually available: `ResidueField.map F` surjective, which gives the composite because
`residue A` is surjective and `ResidueField.map F` commutes with the residue maps. -/
public theorem exists_sub_mem_maximalIdeal_of_surjective_residueFieldMap {A B : Type*}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (F : A →+* B) [IsLocalHom F]
    (hres : Function.Surjective (ResidueField.map F)) (b : B) :
    ∃ a : A, b - F a ∈ maximalIdeal B :=
  exists_sub_mem_maximalIdeal_of_surjective_residue_comp F
    (fun y => by
      obtain ⟨x, hx⟩ := hres y
      obtain ⟨a, rfl⟩ := residue_surjective (R := A) x
      exact ⟨a, by rw [← hx, ResidueField.map_residue]; rfl⟩) b

end Newton

end DCAG.Etale.PrincipalPowerIso

@[expose] public section

end
