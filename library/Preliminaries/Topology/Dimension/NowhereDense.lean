/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/NowhereDense.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Order.SuccPred.ENat
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.NoetherianSpace
public import Preliminaries.Topology.Dimension.Krull

/-!
# A nowhere dense closed subset has strictly smaller dimension

In a Noetherian space `X`, a closed subset `S` with empty interior misses every irreducible
component: an irreducible component of a Noetherian space contains a nonempty open subset of
`X` (`TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent`,
Stacks 0052 (3)), so a component inside `S` would make `interior S` nonempty. Hence a maximal
chain of irreducible closed subsets of `S`, read in `X`, can always be extended upwards by one
step, and `dim S` is smaller than `dim X` by at least one.

## Main results

* `IsNowhereDense.not_isMax_of_subset`: an irreducible closed subset of a nowhere dense closed
  set is never maximal among the irreducible closed subsets of the ambient Noetherian space.
* `IsNowhereDense.topologicalKrullDim_add_one_le`: `dim S + 1 ≤ dim X`. This is the sharp
  statement, and needs no finiteness or nonemptiness hypothesis, by the conventions
  `dim ∅ = -∞` and `-∞ + 1 = -∞`.
* `IsNowhereDense.toNat_unbotD_topologicalKrullDim_lt`: the same strict inequality between the
  two dimensions read as natural numbers, which is the form a dimension-descending induction
  consumes.
* `toNat_unbotD_topologicalKrullDim_lt_of_isNowhereDense_subspace`: the relative form, between
  two subsets `A ⊆ Y` of a common ambient space with `A` nowhere dense in `Y`, using
  `topologicalKrullDim_preimage_val` (in `Preliminaries.Topology.Dimension.Krull`) to read the
  dimension of `A` in either ambient space.
* `topologicalKrullDim_univ`: the subspace `Set.univ` has the dimension of the whole space.
  Together with the previous statement this is the one case in which absolute nowhere density
  *does* give the relative one, namely `Y = Set.univ`.

## Implementation notes

The finite-dimensionality hypothesis of the strict forms is not an artefact of the proof. Give
`ℕ ∪ {∗}` the topology whose closed sets are the initial segments `{0, …, n}`, all of `ℕ`, and
the whole space. It is Noetherian, `ℕ` is closed in it, and `ℕ` is nowhere dense because every
nonempty open set contains `∗`; both dimensions are `∞`.

The natural-number form needs the ambient dimension to be nonzero, not merely the ambient space
to be nonempty: a nonempty `X` of dimension `0` with `S = ∅` has `dim S = -∞ < 0 = dim X`, while
both read as `0` after `WithBot.unbotD 0` and `ENat.toNat`. That extra hypothesis is exactly the
one a descending induction has in hand in its inductive step.
-/

@[expose] public section

open Order Set Topology TopologicalSpace

universe u

variable {X : Type u} [TopologicalSpace X]

/-- An element of `WithBot ℕ∞` that is neither `-∞` nor `∞` is a natural number. -/
private theorem exists_natCast_of_ne_bot_of_ne_top {x : WithBot ℕ∞} (hb : x ≠ ⊥) (ht : x ≠ ⊤) :
    ∃ n : ℕ, x = (n : WithBot ℕ∞) := by
  cases hx : x with
  | bot => exact absurd hx hb
  | coe e =>
    cases e with
    | top => exact absurd hx ht
    | coe n => exact ⟨n, rfl⟩

/-- A nowhere dense closed set contains no irreducible component of a Noetherian space. -/
private theorem IsNowhereDense.false_of_subset_irreducibleComponent [NoetherianSpace X]
    {S : Set X} (hnd : IsNowhereDense S) (hclosed : IsClosed S) {Z : Set X}
    (hZ : Z ∈ irreducibleComponents X) (hZS : Z ⊆ S) : False := by
  obtain ⟨o, hoopen, ⟨x, hx⟩, hoZ⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent Z hZ
  rw [IsNowhereDense, hclosed.closure_eq] at hnd
  simpa [hnd] using interior_maximal (hoZ.trans hZS) hoopen hx

/-- **An irreducible closed subset of a nowhere dense closed set is never maximal.** In a
Noetherian space a maximal irreducible closed subset is an irreducible component, and an
irreducible component contains a nonempty open subset of the ambient space, which a nowhere
dense set does not. -/
theorem IsNowhereDense.not_isMax_of_subset [NoetherianSpace X] {S : Set X}
    (hnd : IsNowhereDense S) (hclosed : IsClosed S) (A : IrreducibleCloseds X)
    (hA : (A : Set X) ⊆ S) : ¬ IsMax A := by
  intro hmax
  obtain ⟨u, hu, hAu⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible (A : Set X) A.isIrreducible
  have hle : A ≤ (⟨u, hu.1, isClosed_of_mem_irreducibleComponents u hu⟩ : IrreducibleCloseds X) :=
    hAu
  have heq : u = (A : Set X) := Set.Subset.antisymm (hmax hle) hAu
  exact hnd.false_of_subset_irreducibleComponent hclosed hu (heq ▸ hA)

/-- **A nowhere dense closed subset of a Noetherian space has dimension at least one less.**
No finiteness or nonemptiness hypothesis is needed: when `S` is empty both `dim S` and
`dim S + 1` are `-∞`, and when `dim S = ∞` so is `dim X`. -/
theorem IsNowhereDense.topologicalKrullDim_add_one_le [NoetherianSpace X] {S : Set X}
    (hnd : IsNowhereDense S) (hclosed : IsClosed S) :
    topologicalKrullDim S + 1 ≤ topologicalKrullDim X := by
  have hmono : topologicalKrullDim S ≤ topologicalKrullDim X :=
    topologicalKrullDim_subspace_le X S
  rcases eq_or_ne (topologicalKrullDim S) ⊥ with h | hbot
  · rw [h]; simp
  rcases eq_or_ne (topologicalKrullDim S) ⊤ with h | htop
  · rw [le_antisymm le_top (le_trans (le_of_eq h.symm) hmono)]; exact le_top
  obtain ⟨n, h⟩ := exists_natCast_of_ne_bot_of_ne_top hbot htop
  have hn : (n : WithBot ℕ∞) ≤ krullDim (IrreducibleCloseds S) := h.ge
  obtain ⟨p, hp⟩ := le_krullDim_iff.mp hn
  have hstrict : StrictMono
      (IrreducibleCloseds.map (Subtype.val : S → X) IsInducing.subtypeVal.continuous) :=
    IrreducibleCloseds.map_strictMono_of_isInducing IsInducing.subtypeVal
  set F := IrreducibleCloseds.map (Subtype.val : S → X) IsInducing.subtypeVal.continuous
    with hFdef
  have hlast : (F p.last : Set X) ⊆ S := by
    rw [hFdef, IrreducibleCloseds.coe_map]
    exact hclosed.closure_subset_iff.mpr (by rintro x ⟨y, -, rfl⟩; exact y.2)
  obtain ⟨Z, hZ⟩ := not_isMax_iff.mp (hnd.not_isMax_of_subset hclosed (F p.last) hlast)
  have hheight : (n : ℕ∞) ≤ height (F p.last) := by
    have hq := length_le_height_last (p := p.map F hstrict)
    rw [LTSeries.last_map] at hq
    exact hp ▸ hq
  have hstep : (n : ℕ∞) + 1 ≤ height Z := le_trans (by gcongr) (height_add_one_le hZ)
  rw [h]
  refine le_trans ?_ (height_le_krullDim Z)
  exact_mod_cast hstep

/-- A nowhere dense closed subset of a Noetherian space of finite dimension `m` has dimension
below `m`, provided the space has a point. -/
private theorem IsNowhereDense.exists_natCast_topologicalKrullDim_lt [NoetherianSpace X]
    {S : Set X} (hnd : IsNowhereDense S) (hclosed : IsClosed S)
    (hbot : topologicalKrullDim X ≠ ⊥) (hfin : topologicalKrullDim X ≠ ⊤) :
    ∃ m : ℕ, topologicalKrullDim X = m ∧ topologicalKrullDim S < m := by
  obtain ⟨m, hm⟩ := exists_natCast_of_ne_bot_of_ne_top hbot hfin
  exact ⟨m, hm, ENat.WithBot.add_one_le_natCast_iff.mp
    (hm ▸ hnd.topologicalKrullDim_add_one_le hclosed)⟩

/-- **The strict dimension drop, read as natural numbers.** `fun x => (x.unbotD 0).toNat` is how
a descending induction reads `dim` as a natural number; the hypothesis that the ambient measure
is nonzero is what makes the reading faithful, and is exactly what such an induction has in its
inductive step. -/
theorem IsNowhereDense.toNat_unbotD_topologicalKrullDim_lt [NoetherianSpace X] {S : Set X}
    (hnd : IsNowhereDense S) (hclosed : IsClosed S) (hfin : topologicalKrullDim X ≠ ⊤)
    (hpos : ((topologicalKrullDim X).unbotD 0).toNat ≠ 0) :
    ((topologicalKrullDim S).unbotD 0).toNat < ((topologicalKrullDim X).unbotD 0).toNat := by
  have hbot : topologicalKrullDim X ≠ ⊥ := by
    intro h
    rw [h] at hpos
    exact hpos (by simp)
  obtain ⟨m, hm, hlt⟩ := hnd.exists_natCast_topologicalKrullDim_lt hclosed hbot hfin
  have hX : ((topologicalKrullDim X).unbotD 0).toNat = m := by rw [hm]; simp
  rw [hX]
  rcases eq_or_ne (topologicalKrullDim S) ⊥ with h | hSbot
  · rw [h]
    simpa using Nat.pos_of_ne_zero (hX ▸ hpos)
  obtain ⟨j, hj⟩ := exists_natCast_of_ne_bot_of_ne_top hSbot (ne_top_of_lt hlt)
  rw [hj] at hlt ⊢
  have hcoe : ((j : ℕ∞) : WithBot ℕ∞) < ((m : ℕ∞) : WithBot ℕ∞) := hlt
  simpa using (by exact_mod_cast WithBot.coe_lt_coe.mp hcoe : j < m)

/-- **A subset that is closed in the ambient space and nowhere dense in a subspace containing
it has strictly smaller natural-number dimension than that subspace.** This is the relative
form, stated between two subsets of a common ambient space: it is
`IsNowhereDense.toNat_unbotD_topologicalKrullDim_lt` applied inside the subspace `Y`, with
`topologicalKrullDim_preimage_val` identifying the dimension of `A` read in `Y` with its
dimension read in `X`. -/
theorem toNat_unbotD_topologicalKrullDim_lt_of_isNowhereDense_subspace {Y A : Set X}
    [NoetherianSpace Y] (hA : A ⊆ Y) (hclosed : IsClosed A)
    (hnd : IsNowhereDense ((Subtype.val : Y → X) ⁻¹' A))
    (hfin : topologicalKrullDim Y ≠ ⊤)
    (hpos : ((topologicalKrullDim Y).unbotD 0).toNat ≠ 0) :
    ((topologicalKrullDim A).unbotD 0).toNat < ((topologicalKrullDim Y).unbotD 0).toNat := by
  rw [← topologicalKrullDim_preimage_val Y A hA]
  exact hnd.toNat_unbotD_topologicalKrullDim_lt (hclosed.preimage continuous_subtype_val) hfin hpos

/-- **The subspace `Set.univ` has the dimension of the whole space.** With
`isNowhereDense_preimage_val_iff_forall_irreducibleComponents` this isolates the one case in
which absolute nowhere density is the relative one: for `Y = Set.univ` the subspace is
homeomorphic to the ambient space, so the two notions, and the two dimensions, agree. -/
theorem topologicalKrullDim_univ :
    topologicalKrullDim (Set.univ : Set X) = topologicalKrullDim X :=
  (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq
