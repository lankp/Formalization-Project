/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/CodimensionOpen.lean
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
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Codimension of an irreducible closed subset is local on an open subset

Let `X` be a topological space, let `Y ⊆ X` be an irreducible closed subset, and let `U ⊆ X` be
open with `Y ∩ U ≠ ∅`. Then `Y ∩ U` is an irreducible closed subset of the subspace `U`, and

    codim (Y, X) = codim (Y ∩ U, U).

## The encoding of codimension

There is no `codim` in Mathlib. Following Stacks 02I3, the codimension of an irreducible closed
subset `Y ⊆ X` is the supremum of the lengths `e` of strict chains

    Y = Y₀ ⊊ Y₁ ⊊ … ⊊ Y_e

of irreducible closed subsets of `X` starting at `Y`. That is exactly the *coheight* of `Y` in the
poset `TopologicalSpace.IrreducibleCloseds X`, ordered by inclusion: `Order.coheight` of an element
of a preorder is the supremum of the lengths of strict chains ascending from it. So throughout,
`codim (Y, X)` is spelled `Order.coheight (Y : TopologicalSpace.IrreducibleCloseds X)`.

Irreducible closed subsets of the subspace `U` are, via `Subtype.val ⁻¹' ·` and `closure`, in
inclusion-preserving bijection with the irreducible closed subsets of `X` that meet `U`
(`TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding`). Under that bijection `Y`
corresponds to `Y ∩ U`, and the statement above is the invariance of coheight under an order
isomorphism onto an upward-closed piece of the poset.

## Main definitions

* `TopologicalSpace.IrreducibleCloseds.comapOpenEmbedding`: the irreducible closed subset
  `f ⁻¹' Y` of `W`, for `f : W → X` an open embedding whose image meets the irreducible closed
  subset `Y` of `X`.
* `TopologicalSpace.IrreducibleCloseds.restrictOpen`: the irreducible closed subset `Y ∩ U` of the
  subspace `U`, for `Y` an irreducible closed subset of `X` meeting the open set `U`. It is the
  case `f = Subtype.val` of the previous one.

## Implementation notes

The proof goes through `Topology.IsOpenEmbedding.coheight_map`, which carries no separation or
sobriety hypotheses; this matches Stacks, which imposes none. The variant
`Topology.IsOpenEmbedding.coheight_eq` needs `[QuasiSober] [T0Space]` on both spaces because it
speaks about *points* under the specialization order, and is not used here.

Mathlib's `AlgebraicGeometry.coheight_eq_of_isOpenImmersion` is the scheme-level corollary,
about the coheight of a *point* of a scheme in the specialization order along an open immersion.
The topological statement of 02I4 — about irreducible closed subsets of an arbitrary topological
space — is the one proved here.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopologicalSpace.IrreducibleCloseds

variable {X : Type*} [TopologicalSpace X] {U : Set X}

section OpenEmbedding

variable {W : Type*} [TopologicalSpace W] {f : W → X}

/-- For `Y` an irreducible closed subset of `X` and `f : W → X` an open embedding whose image
meets `Y`, the trace `f ⁻¹' Y`, viewed as an irreducible closed subset of `W`.

It is closed because `Y` is closed and `f` is continuous, and irreducible because a nonempty
preimage of an irreducible set under an open embedding is preirreducible. -/
def comapOpenEmbedding (Y : IrreducibleCloseds X) (hf : IsOpenEmbedding f)
    (h : (f ⁻¹' (Y : Set X)).Nonempty) : IrreducibleCloseds W where
  carrier := f ⁻¹' (Y : Set X)
  isIrreducible' := ⟨h, Y.isIrreducible.isPreirreducible.preimage hf⟩
  isClosed' := Y.isClosed.preimage hf.continuous

/-- The underlying set of `Y.comapOpenEmbedding hf h` is the preimage `f ⁻¹' Y`. -/
@[simp]
lemma coe_comapOpenEmbedding (Y : IrreducibleCloseds X) (hf : IsOpenEmbedding f)
    (h : (f ⁻¹' (Y : Set X)).Nonempty) :
    (Y.comapOpenEmbedding hf h : Set W) = f ⁻¹' (Y : Set X) :=
  rfl

end OpenEmbedding

omit [TopologicalSpace X] in
/-- A point of `Y ∩ U` is a point of the subspace `U` lying in `Y`, so `Y ∩ U ≠ ∅` says exactly
that the trace of `Y` on `U` is nonempty. -/
lemma nonempty_preimage_val_of_inter_nonempty {Y : Set X}
    (h : (Y ∩ U).Nonempty) : (Subtype.val ⁻¹' Y : Set U).Nonempty :=
  let ⟨_, hxY, hxU⟩ := h; ⟨⟨_, hxU⟩, hxY⟩

/-- For `Y` an irreducible closed subset of `X` and `U ⊆ X` open with `Y ∩ U` nonempty, the
intersection `Y ∩ U`, viewed as an irreducible closed subset of the subspace `U`.

Concretely the carrier is `Subtype.val ⁻¹' Y`, whose image in `X` is `Y ∩ U`
(`IrreducibleCloseds.image_coe_restrictOpen`). It is closed in `U` because `Y` is closed in `X`,
and irreducible because the preimage of an irreducible set under an open embedding is
preirreducible once it is nonempty. -/
@[ega "0 2.1.6"]
def restrictOpen (Y : IrreducibleCloseds X) (hU : IsOpen U)
    (h : ((Y : Set X) ∩ U).Nonempty) : IrreducibleCloseds U :=
  Y.comapOpenEmbedding hU.isOpenEmbedding_subtypeVal
    (nonempty_preimage_val_of_inter_nonempty h)

/-- The underlying set of `Y.restrictOpen hU h` is the preimage `Subtype.val ⁻¹' Y` in `U`. -/
@[simp]
lemma coe_restrictOpen (Y : IrreducibleCloseds X) (hU : IsOpen U)
    (h : ((Y : Set X) ∩ U).Nonempty) :
    (Y.restrictOpen hU h : Set U) = Subtype.val ⁻¹' (Y : Set X) :=
  rfl

end TopologicalSpace.IrreducibleCloseds
