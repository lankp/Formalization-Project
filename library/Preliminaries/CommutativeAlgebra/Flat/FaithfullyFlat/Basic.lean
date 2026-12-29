/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/FaithfullyFlat/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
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
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Preliminaries.Tags.StacksAttribute
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Faithfully flat modules and algebras

## Main results

* `faithfullyFlat_of_flat_of_isLocalHom`: a flat local homomorphism of local rings is faithfully
  flat.
-/

@[expose] public section

open Module TensorProduct

universe u v

variable (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]

-- ===== merged from Sec39/Tag00HQ =====

open PrimeSpectrum

-- ===== merged from Sec39/Tag00HO =====

/-!
### Faithful flatness detects zero maps, and the local case

Mathlib states the two remaining tags of this file.

Stacks 00HO — an `R`-module is faithfully flat exactly when it is flat and detects zero maps,
`α = 0` iff `α ⊗ id_M = 0` — is `Module.FaithfullyFlat.iff_zero_iff_rTensor_zero`, with the two
modules implicit and the inner biconditional stated in the other direction; the `lTensor`
variant is `Module.FaithfullyFlat.iff_zero_iff_lTensor_zero`.

Stacks 00HR — a flat local ring homomorphism of local rings is faithfully flat — is
`Module.FaithfullyFlat.of_flat_of_isLocalHom`, stated for the module rather than for the ring
map, which is the same thing by `RingHom.FaithfullyFlat`.
-/

add_to_stacks 00HO "with the two modules implicit and the inner biconditional the other way
  round" Module.FaithfullyFlat.iff_zero_iff_rTensor_zero
add_to_sga "1 IV 2.1" Module.FaithfullyFlat.iff_zero_iff_rTensor_zero
add_to_ega "0 6.6.1" "more general" Module.FaithfullyFlat.iff_zero_iff_rTensor_zero
add_to_ega "IV 2.2.7" "special case" Module.FaithfullyFlat.iff_zero_iff_rTensor_zero
add_to_ega "0 6.4.1" "(a) ⇔ (c)" Module.FaithfullyFlat.iff_zero_iff_rTensor_zero
add_to_stacks 00HO "the `lTensor` variant" Module.FaithfullyFlat.iff_zero_iff_lTensor_zero
add_to_sga "1 IV 2.1" Module.FaithfullyFlat.iff_zero_iff_lTensor_zero
add_to_ega "0 6.4.1" Module.FaithfullyFlat.iff_zero_iff_lTensor_zero
add_to_ega "0 6.6.1" "more general" Module.FaithfullyFlat.iff_zero_iff_lTensor_zero
add_to_ega "IV 2.2.7" "special case" Module.FaithfullyFlat.iff_zero_iff_lTensor_zero
add_to_stacks 00HR Module.FaithfullyFlat.of_flat_of_isLocalHom
add_to_sga "1 IV 2.6" "(i), special case" Module.FaithfullyFlat.of_flat_of_isLocalHom
add_to_ega "0 6.6.1" "(e) ⇒ (a), special case" Module.FaithfullyFlat.of_flat_of_isLocalHom
add_to_ega "0 6.6.2" "partial, special case" Module.FaithfullyFlat.of_flat_of_isLocalHom
add_to_ega "IV 2.5.5.4" "special case" Module.FaithfullyFlat.of_flat_of_isLocalHom
add_to_sga "1 IV 2.2" "case M = B"
  Module.FaithfullyFlat.of_flat_of_isLocalHom

/-- A flat local homomorphism of local rings is faithfully flat: Stacks 00HR read at the
algebra structure the ring homomorphism itself induces, rather than at a module.  The
`Module`-level statement is Mathlib's `Module.FaithfullyFlat.of_flat_of_isLocalHom`. -/
@[ega "0 6.6.1" "(e) ⇒ (a), special case",
  ega "0 6.6.2" "partial, special case",
  sga "1 IV 2.2" "special case",
  sga "1 IV 2.6" "(i), special case"]
theorem faithfullyFlat_of_flat_of_isLocalHom {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (φ : A →+* B) [IsLocalHom φ] (hφ : φ.Flat) :
    φ.FaithfullyFlat := by
  let := φ.toAlgebra
  have : Module.Flat A B := hφ
  have : IsLocalHom (algebraMap A B) := by rwa [RingHom.algebraMap_toAlgebra]
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom
