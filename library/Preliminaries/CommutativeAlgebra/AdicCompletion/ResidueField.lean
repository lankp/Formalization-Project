/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init
import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
import Preliminaries.Tags.Attribute

/-!
# The homomorphism from a Noetherian local ring to its completion

The homomorphism `R → R^` from a Noetherian local ring to its completion is a flat local
homomorphism of Noetherian local rings with `𝔪R^ = 𝔪^`, and it is an isomorphism on residue fields.

## Main results

* `AdicCompletion.isNoetherianRing_and_flat_and_map_maximalIdeal_eq`: these properties.
* `AdicCompletion.isSeparable_residueField`: the extension of residue fields is separable.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 2.19 and
  Reminder 5.3.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 00MB, 031C and 0316.
-/

public section

open IsLocalRing

universe u

namespace AdicCompletion

/-- **Reminder 5.3** (`remind:completion-completion`): the `𝔪`-adic completion `Â` of a Noetherian
local ring `(A, 𝔪, k)` is a Noetherian local ring, flat over `A`, with maximal ideal `𝔪Â` and
residue field `k`.  Hence Lemma 5.2 applies to `A → Â`.  The parts are Mathlib's
`AdicCompletion.maximalIdeal_eq_map`, `AdicCompletion.residueField_map_bijective`,
`AdicCompletion.flat_of_isNoetherian`, and for the Noetherian property AxiomMath's
`AdicCompletion.isNoetherianRing` ([Stacks, Tag 0316]).

Source statement: "Let $(R,\mathfrak{m},k)$ be a Noetherian local ring. Denote by $\widehat{R}$ its
$\mathfrak{m}$-adic completion. [...] $\widehat{R}$ is a Noetherian ring, $R \to \widehat{R}$ is
flat, and $\widehat{R}/\mathfrak{m}\widehat{R} = k$. [...] Hence, $\widehat{R}$ is local with
maximal ideal $\mathfrak{m}\widehat{R}$. Consequently, [Lemma 5.2] applies to
$R \to \widehat{R}$." -/
@[paper Lan26m "remind:completion-completion"]
theorem isNoetherianRing_and_flat_and_map_maximalIdeal_eq (A : Type u) [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] :
    IsNoetherianRing (AdicCompletion (maximalIdeal A) A) ∧
      Module.Flat A (AdicCompletion (maximalIdeal A) A) ∧
      (maximalIdeal A).map (algebraMap A (AdicCompletion (maximalIdeal A) A)) =
        maximalIdeal (AdicCompletion (maximalIdeal A) A) ∧
      Function.Bijective (ResidueField.map (algebraMap A (AdicCompletion (maximalIdeal A) A))) :=
  ⟨AdicCompletion.isNoetherianRing _, flat_of_isNoetherian _,
    maximalIdeal_eq_map.symm, residueField_map_bijective A⟩

/-- **Lemma 2.19** (`lem:regular-completion`), (the example): the residue field of the completion
`R^` of a Noetherian local ring `R` is separable over that of `R`, as the two are equal.  With
`isNoetherianRing_and_flat_and_map_maximalIdeal_eq` this says that `R → R^` satisfies the hypotheses
of the lemma; that it is a local homomorphism is an instance of Mathlib.

Source statement: "(e.g. $R^\prime = \widehat{R}$ [Tags 00MB and 031C])" -/
@[paper Lan26m "lem:regular-completion" "(the example)"]
instance isSeparable_residueField (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    Algebra.IsSeparable (ResidueField R) (ResidueField (AdicCompletion (maximalIdeal R) R)) :=
  .of_equiv_equiv (RingEquiv.refl (ResidueField R))
    (RingEquiv.ofBijective _ (residueField_map_bijective R)) rfl

end AdicCompletion
