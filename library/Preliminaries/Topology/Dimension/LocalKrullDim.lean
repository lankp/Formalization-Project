/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/LocalKrullDim.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Scheme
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
import Preliminaries.Topology.Dimension.CodimensionOpen
public import Preliminaries.Topology.Dimension.Krull
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Local dimension of a topological space

## Main results

* `TopologicalSpace.topologicalKrullDim_eq_iSup_topologicalKrullDimAt`: the dimension of a space is
  the supremum of its dimensions at its points.

## References

* [Stacks Project, Tag 0B7I](https://stacks.math.columbia.edu/tag/0B7I)
-/

@[expose] public section

namespace TopologicalSpace

/-- Restriction to an open subset is strictly monotone on irreducible closed subsets that meet it:
if `Z₁ ⊊ Z₂` and both meet `U`, the restrictions are again strictly nested. Since `Z₁` is a proper
closed subset of the irreducible `Z₂`, the set `Z₂ \ Z₁` is a nonempty open subset of `Z₂`; as
`Z₂ ∩ U` is another one, preirreducibility of `Z₂` makes them meet, and a common point witnesses
the strict inclusion. -/
private lemma restrictOpen_carrier_ssubset {X : Type*} [TopologicalSpace X]
    (Z₁ Z₂ : IrreducibleCloseds X) {U : Set X} (hU : IsOpen U)
    (h12 : Z₁.carrier ⊂ Z₂.carrier)
    (hZ₁U : (Z₁.carrier ∩ U).Nonempty) (hZ₂U : (Z₂.carrier ∩ U).Nonempty) :
    (Z₁.restrictOpen hU hZ₁U).carrier ⊂ (Z₂.restrictOpen hU hZ₂U).carrier := by
  simp only [IrreducibleCloseds.restrictOpen]
  constructor
  · intro ⟨y, hy_in_U⟩ hy₁
    exact h12.subset hy₁
  · have hpre := Z₂.isIrreducible'.isPreirreducible
    have hopen_compl : IsOpen Z₁.carrier.compl := Z₁.isClosed'.isOpen_compl
    have hZ₂_compl_ne : (Z₂.carrier ∩ Z₁.carrier.compl).Nonempty := by
      obtain ⟨y, hy₂, hy₁⟩ := Set.exists_of_ssubset h12
      exact ⟨y, hy₂, hy₁⟩
    have hmeet := hpre U Z₁.carrier.compl hU hopen_compl hZ₂U hZ₂_compl_ne
    obtain ⟨y, hy₂, hyU, hy_not_Z₁⟩ := hmeet
    intro h_sub
    have : (⟨y, hyU⟩ : ↥U) ∈ Subtype.val ⁻¹' Z₂.carrier := hy₂
    have : (⟨y, hyU⟩ : ↥U) ∈ Subtype.val ⁻¹' Z₁.carrier := h_sub this
    exact hy_not_Z₁ this

/-- Restricting a chain of irreducible closed subsets to an open set containing a point
of its bottom member gives a chain of the same length in the subspace, so the chain's
length bounds the dimension of the subspace. -/
lemma length_le_topologicalKrullDim_of_mem {X : Type*} [TopologicalSpace X]
    (p : LTSeries (IrreducibleCloseds X))
    (U : Set X) (hU : IsOpen U) (x : X) (hxU : x ∈ U)
    (hx : x ∈ (RelSeries.head p).carrier) :
    (p.length : WithBot ℕ∞) ≤ topologicalKrullDim ↥U := by
  have hx_in_all : ∀ i : Fin (p.length + 1), x ∈ (p.toFun i).carrier :=
    fun i => (LTSeries.monotone p (Fin.zero_le i)) hx
  have hU_meet : ∀ i : Fin (p.length + 1), ((p.toFun i).carrier ∩ U).Nonempty :=
    fun i => ⟨x, hx_in_all i, hxU⟩
  let q : LTSeries (IrreducibleCloseds ↥U) :=
    { length := p.length
      toFun := fun i => (p.toFun i).restrictOpen hU (hU_meet i)
      step := fun i =>
        restrictOpen_carrier_ssubset (p.toFun i.castSucc) (p.toFun i.succ) hU
          (p.step i) (hU_meet i.castSucc) (hU_meet i.succ) }
  calc (p.length : WithBot ℕ∞) = (q.length : WithBot ℕ∞) := rfl
    _ ≤ topologicalKrullDim ↥U := by
        unfold topologicalKrullDim Order.krullDim
        exact le_iSup (fun (s : LTSeries (IrreducibleCloseds ↥U)) =>
          (s.length : WithBot ℕ∞)) q

/-- **Stacks 0B7I.** The Krull dimension of a topological space is the supremum of its
dimensions at its points. When `X` is empty both sides are `⊥ = -∞`. -/
@[stacks 0B7I, ega "0 14.1.6"]
theorem topologicalKrullDim_eq_iSup_topologicalKrullDimAt (X : Type*) [TopologicalSpace X] :
    topologicalKrullDim X = ⨆ x : X, topologicalKrullDimAt X x := by
  apply le_antisymm
  · -- Every chain lives in every open neighbourhood of a point of its bottom member.
    unfold topologicalKrullDim Order.krullDim
    apply iSup_le
    intro p
    obtain ⟨x, hx⟩ := p.head.isIrreducible'.nonempty
    refine le_trans ?_ (le_iSup (topologicalKrullDimAt X) x)
    exact le_iInf fun U ↦ length_le_topologicalKrullDim_of_mem p U.1 U.2.2 x U.2.1 hx
  · exact iSup_le topologicalKrullDimAt_le_topologicalKrullDim

end TopologicalSpace

end

@[expose] public section

open AlgebraicGeometry CategoryTheory

end
