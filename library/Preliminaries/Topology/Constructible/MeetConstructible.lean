/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Constructible/MeetConstructible.lean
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
# Stacks 09YI: intersection of a constructible set with a constructible set

Let `X` be a topological space whose topology has a basis consisting of
quasi-compact open subsets (i.e. `PrespectralSpace X`). Let `E, E' ⊆ X`
be constructible subsets of `X`. Then the intersection `E ∩ E'`, viewed
as a subset of the topological subspace `E ⊆ X`, is constructible.

In Lean we phrase "`E ∩ E'` viewed inside `E`" as the preimage of `E'`
under the subtype inclusion `Subtype.val : E → X`; this preimage is the
canonical identification of `E ∩ E'` inside the subspace `E`.

The strategy follows the Stacks proof: combine the facts that

* every constructible set is retrocompact (Stacks 09YH); and
* if `T ⊆ X` is retrocompact and the topology of `X` has a basis of
  quasi-compact opens, then for every constructible set `E' ⊆ X` the
  intersection `E' ∩ T` is constructible in `T` (Stacks 09YF).

The second statement is proved by checking, via
`Topology.IsConstructible.preimage`, that for every retrocompact open
`V ⊆ X`, the preimage `(Subtype.val : T → X) ⁻¹' V` is retrocompact in
`T`. We verify this last fact by using the basis-of-quasi-compact-opens
hypothesis to write any compact open of `T` as `Subtype.val ⁻¹' W'` for
some quasi-compact open `W'` of `X`, and then applying the retrocompactness
of both `V` and `T`.

For "every constructible set is retrocompact" (with no extra hypothesis
on the ambient topology), we use the structural normal-form induction
principle `BooleanSubalgebra.closure_sdiff_sup_induction`: every
constructible set is a finite union of "differences" `U \ V` with `U, V`
retrocompact open. Such a difference `U \ V` is retrocompact because
`(U \ V) ∩ W = (U ∩ W) \ V` is a closed subset of the quasi-compact open
set `U ∩ W`. Unions of retrocompact sets are retrocompact, which closes
the induction.
-/

@[expose] public section

open Set Topology TopologicalSpace
open scoped Set.Notation

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The collection of retrocompact open subsets of `X` is a sublattice of `Set X`
(closed under finite unions and finite intersections) containing both `⊥` and `⊤`.
This is the auxiliary fact needed to invoke
`BooleanSubalgebra.closure_sdiff_sup_induction` on the generating set used to
define `Topology.IsConstructible`. -/
lemma isSublattice_isOpen_and_isRetrocompact :
    IsSublattice {U : Set X | IsOpen U ∧ IsRetrocompact U} :=
  ⟨fun _s hs _t ht ↦ ⟨hs.1.union ht.1, hs.2.union ht.2⟩,
   fun _s hs _t ht ↦ ⟨hs.1.inter ht.1, hs.2.inter_isOpen ht.2 ht.1⟩⟩

/-- The empty set is a retrocompact open subset of `X`. -/
lemma bot_mem_isOpen_and_isRetrocompact :
    (⊥ : Set X) ∈ {U : Set X | IsOpen U ∧ IsRetrocompact U} :=
  ⟨isOpen_empty, .empty⟩

/-- The whole space is a retrocompact open subset of `X`. -/
lemma top_mem_isOpen_and_isRetrocompact :
    (⊤ : Set X) ∈ {U : Set X | IsOpen U ∧ IsRetrocompact U} :=
  ⟨isOpen_univ, .univ⟩

/-- The difference `U \ V` of two retrocompact open sets is retrocompact.

Intersecting with a quasi-compact open `W ⊆ X` gives
`(U \ V) ∩ W = (U ∩ W) \ V`, a closed subset of the quasi-compact set
`U ∩ W`. Closed subsets of quasi-compact sets are quasi-compact. -/
private lemma IsRetrocompact_sdiff_of_isOpen_isRetrocompact
    {U V : Set X} (hUcomp : IsRetrocompact U)
    (hVopen : IsOpen V) :
    IsRetrocompact (U \ V) := by
  intro W hWcomp hWopen
  -- `(U \ V) ∩ W = Vᶜ ∩ (U ∩ W)` is the intersection of the compact set `U ∩ W`
  -- with the closed set `Vᶜ`, hence quasi-compact.
  rw [show (U \ V) ∩ W = Vᶜ ∩ (U ∩ W) from by
    ext x; simp [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff]; tauto]
  exact (hUcomp hWcomp hWopen).inter_left hVopen.isClosed_compl

/-- **Stacks 09YH.** Every constructible subset of a topological space is
retrocompact (no further hypothesis on `X`).

We use the normal-form induction principle on Boolean subalgebra closures:
every constructible set is a finite union of differences `U \ V` of two
retrocompact open sets, and both retrocompact-open differences and finite
unions of retrocompact sets are retrocompact. -/
@[ega "0 9.1.13" "special case",
  ega "0 9.1.4",
  ega "0 9.1.5" "partial",
  ega "IV 1.8.1" "partial",
  ega "IV 1.9.5" "(v), special case"]
theorem IsRetrocompact_of_IsConstructible
    {E : Set X} (hE : IsConstructible E) : IsRetrocompact E := by
  induction E, hE using BooleanSubalgebra.closure_sdiff_sup_induction
    (isSublattice := isSublattice_isOpen_and_isRetrocompact)
    (bot_mem := bot_mem_isOpen_and_isRetrocompact)
    (top_mem := top_mem_isOpen_and_isRetrocompact) with
  | sdiff U hU V hV => exact IsRetrocompact_sdiff_of_isOpen_isRetrocompact hU.2 hV.1
  | sup s _ t _ hs' ht' => exact hs'.union ht'
