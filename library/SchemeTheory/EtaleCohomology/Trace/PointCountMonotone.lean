/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Trace/PointCountMonotone.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.Varieties.Curve.Defs
import Mathlib.RingTheory.FiniteLength

/-!
# The closed points of a curve
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.EtaleCohomology

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

omit [Finite k] in
/-- A curve over a field has infinitely many closed points. -/
theorem infinite_closedPoints_of_isCurve [IsCurve k f] : (closedPoints X).Infinite := by
  intro hfin
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hclosed : IsClosed (closedPoints X) := by
    rw [← Set.biUnion_of_singleton (closedPoints X)]
    exact hfin.isClosed_biUnion fun x hx ↦ hx
  have huniv : closedPoints X = Set.univ := by
    have := closure_closedPoints (X := X)
    rwa [hclosed.closure_eq] at this
  have hη : IsClosed ({genericPoint X} : Set X) :=
    (huniv ▸ Set.mem_univ _ : genericPoint X ∈ closedPoints X)
  have hsub : Subsingleton X := by
    have hmem (x : X) : x ∈ ({genericPoint X} : Set X) := by
      rw [← hη.closure_eq, (genericPoint_spec X).def]; exact Set.mem_univ x
    exact ⟨fun x y ↦ (hmem x).trans (hmem y).symm⟩
  have h1 := IsCurve.topologicalKrullDim_eq_one (k := k) f
  have : Subsingleton (TopologicalSpace.IrreducibleCloseds X) := ⟨fun A B ↦ by
    obtain ⟨a, ha⟩ := A.isIrreducible.nonempty
    obtain ⟨b, hb⟩ := B.isIrreducible.nonempty
    ext x
    exact ⟨fun _ ↦ Subsingleton.elim b x ▸ hb, fun _ ↦ Subsingleton.elim a x ▸ ha⟩⟩
  have : Nonempty (TopologicalSpace.IrreducibleCloseds X) :=
    ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩⟩
  have h0 : topologicalKrullDim X = 0 := Order.krullDim_eq_zero
  exact zero_ne_one (h0.symm.trans h1)

end DCAG.EtaleCohomology
