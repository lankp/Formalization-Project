/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/KrullDimension/Module.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.RingTheory.KrullDimension.Module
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
public import Mathlib.Order.CompletePartialOrder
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

/-!
# The dimension of the support in a short exact sequence

## Main results

* `Module.supportDim_of_exact`: `dim Supp(N) = max (dim Supp(M)) (dim Supp(P))` for an exact
  sequence `0 → M → N → P → 0`.

## References

* [Stacks Project, Tag 0B51](https://stacks.math.columbia.edu/tag/0B51)
-/

@[expose] public section

@[expose] public section

namespace DCAG.KrullDimension.SupportDimension

open Order

/-- The Krull dimension of a subset of a preorder is monotone in that subset. -/
private lemma krullDim_le_of_subset {α : Type*} [Preorder α] {s t : Set α} (h : s ⊆ t) :
    krullDim s ≤ krullDim t :=
  krullDim_le_of_strictMono (Set.inclusion h) fun _ _ hab ↦ hab

/-- A chain in a union of upper sets has all of its members in a single member of the family:
its smallest member `l 0` lies in some `s i`, and every `l j` is above `l 0`, hence in `s i`. -/
private lemma exists_forall_mem_of_isUpperSet {α ι : Type*} [Preorder α] {s : ι → Set α}
    (hs : ∀ i, IsUpperSet (s i)) (l : LTSeries (⋃ i, s i : Set α)) :
    ∃ i, ∀ j, (l j : α) ∈ s i :=
  have ⟨i, h0⟩ := Set.mem_iUnion.mp (l 0).2
  ⟨i, fun j ↦ hs i (l.monotone (Fin.zero_le j)) h0⟩

/-- The Krull dimension of a union of upper sets is the supremum of their Krull dimensions.

Some hypothesis on the family is necessary: the two singletons of a two-element chain have Krull
dimension `0` while their union has Krull dimension `1`. -/
private lemma krullDim_iUnion_of_isUpperSet {α ι : Type*} [Preorder α] {s : ι → Set α}
    (hs : ∀ i, IsUpperSet (s i)) :
    krullDim (⋃ i, s i : Set α) = ⨆ i, krullDim (s i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ krullDim_le_of_subset (Set.subset_iUnion s i))
  rw [krullDim]
  refine iSup_le fun l ↦ ?_
  obtain ⟨i, hi⟩ := exists_forall_mem_of_isUpperSet hs l
  refine le_trans ?_ (le_iSup (fun i ↦ krullDim (s i)) i)
  exact LTSeries.length_le_krullDim ⟨l.length, fun j ↦ ⟨l j, hi j⟩, l.step⟩

/-- The Krull dimension of the union of two upper sets is the larger of their Krull dimensions. -/
private lemma krullDim_union_of_isUpperSet {α : Type*} [Preorder α] {s t : Set α}
    (hs : IsUpperSet s) (ht : IsUpperSet t) :
    krullDim (s ∪ t : Set α) = max (krullDim s) (krullDim t) := by
  rw [Set.union_eq_iUnion, krullDim_iUnion_of_isUpperSet (Bool.forall_bool.mpr ⟨ht, hs⟩),
    iSup_bool_eq, Bool.cond_true, Bool.cond_false]

/-- The support of a module is an upper set of primes: it is stable under specialization. -/
private lemma isUpperSet_support (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : IsUpperSet (Module.support R M) :=
  fun _ _ hpq hp ↦ Module.mem_support_mono hpq hp

/-- **Stacks 0B51**.
Let `R` be a commutative ring and let `0 → M → N → P → 0` be a short exact sequence of
`R`-modules, given by `f : M →ₗ[R] N` injective, `g : N →ₗ[R] P` surjective and
`Function.Exact f g`. Then `dim Supp(N) = max (dim Supp(M)) (dim Supp(P))`.

The source assumes `R` Noetherian and the three modules finite; neither hypothesis is needed
for this formulation of the dimension of the support. -/
@[stacks 0B51]
public theorem _root_.Module.supportDim_of_exact {R M N P : Type*} [CommRing R] [AddCommGroup M]
    [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (h : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) :
    Module.supportDim R N = max (Module.supportDim R M) (Module.supportDim R P) := by
  unfold Module.supportDim
  rw [Module.support_of_exact h hf hg]
  exact krullDim_union_of_isUpperSet (isUpperSet_support R M) (isUpperSet_support R P)

end DCAG.KrullDimension.SupportDimension

namespace Module

end Module
