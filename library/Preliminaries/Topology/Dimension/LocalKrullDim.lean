/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/LocalKrullDim.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Order.BourbakiWitt
public import Preliminaries.Topology.Dimension.Krull
import Preliminaries.Topology.Dimension.CodimensionOpen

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

/-- If `Z₁ ⊊ Z₂` are irreducible closed and both meet the open set `U`, then `Z₁ ∩ U ⊊ Z₂ ∩ U`. -/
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

/-- The length of a chain of irreducible closed subsets bounds from below the dimension of every
open set that meets its bottom member. -/
lemma length_le_topologicalKrullDim_of_mem {X : Type*} [TopologicalSpace X]
    (p : LTSeries (IrreducibleCloseds X))
    (U : Set X) (hU : IsOpen U) (x : X) (hxU : x ∈ U)
    (hx : x ∈ (RelSeries.head p).carrier) :
    (p.length : WithBot ℕ∞) ≤ topologicalKrullDim ↥U := by
  have hx_in_all : ∀ i : Fin (p.length + 1), x ∈ (p.toFun i).carrier :=
    fun i ↦ (LTSeries.monotone p (Fin.zero_le i)) hx
  have hU_meet : ∀ i : Fin (p.length + 1), ((p.toFun i).carrier ∩ U).Nonempty :=
    fun i ↦ ⟨x, hx_in_all i, hxU⟩
  let q : LTSeries (IrreducibleCloseds ↥U) :=
    { length := p.length
      toFun := fun i ↦ (p.toFun i).restrictOpen hU (hU_meet i)
      step := fun i ↦
        restrictOpen_carrier_ssubset (p.toFun i.castSucc) (p.toFun i.succ) hU
          (p.step i) (hU_meet i.castSucc) (hU_meet i.succ) }
  calc (p.length : WithBot ℕ∞) = (q.length : WithBot ℕ∞) := rfl
    _ ≤ topologicalKrullDim ↥U := by
        unfold topologicalKrullDim Order.krullDim
        exact le_iSup (fun (s : LTSeries (IrreducibleCloseds ↥U)) ↦
          (s.length : WithBot ℕ∞)) q

/-- The Krull dimension of a topological space is the supremum of its local Krull dimensions. For an
empty space both are `⊥`. -/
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
