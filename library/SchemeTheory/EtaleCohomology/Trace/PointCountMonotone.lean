/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Trace/PointCountMonotone.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.RingHom.FiniteType
public import SchemeTheory.ConstructionsOfSchemes.FieldToResidue
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Sequences
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import SchemeTheory.Varieties.Curve.Defs

/-!
# Point counts over extensions are monotone along divisibility

Let `X` be a quasi-compact scheme locally of finite type over a finite field `k`. Its number of
points over the extension of degree `n` of `k` is
`N n = ∑_{x ∈ |X|, deg x ∣ n} deg x` (`DCAG.EtaleCohomology.natCard_fieldValuedPoints`). A
closed point of degree dividing `m` has degree dividing `m n`, so `N m ≤ N (m n)`. In terms of
points, `X(k_m) ⊆ X(k_{mn})`. This is one of the two properties of the point counts used in
part (4) of Tag 03V8 (`DCAG.EtaleCohomology.norm_curveEigenvalue_lt`, hypothesis `hmono`).

## Main results

* `DCAG.EtaleCohomology.infinite_closedPoints_of_isCurve`: a curve over a field has infinitely
  many closed points.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.EtaleCohomology

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

omit [Finite k] in
/-- **A curve over a field has infinitely many closed points.** -/
theorem infinite_closedPoints_of_isCurve [IsCurve k f] : (closedPoints X).Infinite := by
  intro hfin
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hclosed : IsClosed (closedPoints X) := by
    rw [← Set.biUnion_of_singleton (closedPoints X)]
    exact hfin.isClosed_biUnion fun x hx => hx
  have huniv : closedPoints X = Set.univ := by
    have := closure_closedPoints (X := X)
    rwa [hclosed.closure_eq] at this
  have hη : IsClosed ({genericPoint X} : Set X) :=
    (huniv ▸ Set.mem_univ _ : genericPoint X ∈ closedPoints X)
  have hsub : Subsingleton X := by
    have hmem (x : X) : x ∈ ({genericPoint X} : Set X) := by
      rw [← hη.closure_eq, (genericPoint_spec X).def]; exact Set.mem_univ x
    exact ⟨fun x y => (hmem x).trans (hmem y).symm⟩
  have h1 := IsCurve.topologicalKrullDim_eq_one (k := k) f
  have : Subsingleton (TopologicalSpace.IrreducibleCloseds X) := ⟨fun A B => by
    obtain ⟨a, ha⟩ := A.isIrreducible.nonempty
    obtain ⟨b, hb⟩ := B.isIrreducible.nonempty
    ext x
    exact ⟨fun _ => Subsingleton.elim b x ▸ hb, fun _ => Subsingleton.elim a x ▸ ha⟩⟩
  have : Nonempty (TopologicalSpace.IrreducibleCloseds X) :=
    ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩⟩
  have h0 : topologicalKrullDim X = 0 := Order.krullDim_eq_zero
  exact zero_ne_one (h0.symm.trans h1)

end DCAG.EtaleCohomology

end
