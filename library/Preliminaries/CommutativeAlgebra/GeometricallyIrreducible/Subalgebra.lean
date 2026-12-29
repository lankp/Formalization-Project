/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIrreducible/Subalgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.RingTheory.Henselian
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Algebra.Colimit.Ring

public import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Geometric irreducibility passes to subalgebras and directed colimits

Let `k` be a field and `S` a `k`-algebra. Three statements are proved.

1. If `S` is geometrically irreducible over `k`, so is every `k`-subalgebra.
2. If every finitely generated `k`-subalgebra of `S` is geometrically irreducible, then so
   is `S`.
3. A directed colimit of geometrically irreducible `k`-algebras is geometrically
   irreducible.

A `k`-algebra `S` is *geometrically irreducible over `k`* when for every field extension
`k'/k` the prime spectrum `Spec (S ⊗[k] k')` is irreducible; recall that an irreducible
space is by convention nonempty. That is `Algebra.IsGeometricallyIrreducible`
[stacks, 037L], spelled there through `AlgebraicGeometry.GeometricallyIrreducible` and
related to the condition on tensor products by
`Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct`,
which is the form the arguments below use. Because that spelling passes through `Spec`,
the field, the algebra and the test extensions all lie in one universe; the three
statements are therefore stated for a `k`-algebra in the universe of `k`, and for a
directed system indexed by and valued in that universe.
-/

@[expose] public section

universe u v w w₁ w₂

open scoped TensorProduct

/-! ## Auxiliary topological lemmas -/

/-- A continuous map with dense range from an irreducible space makes the target
irreducible. -/
@[ega "0 2.1.5" "more general"]
theorem irreducibleSpace_of_denseRange {X : Type*} [TopologicalSpace X]
    {Y : Type*} [TopologicalSpace Y] [IrreducibleSpace X] {g : X → Y}
    (hg : Continuous g) (hd : DenseRange g) : IrreducibleSpace Y := by
  rw [irreducibleSpace_def]
  have h : IsIrreducible (closure (g '' Set.univ)) :=
    (((irreducibleSpace_def X).mp ‹_›).image g hg.continuousOn).closure
  rwa [Set.image_univ, hd.closure_range] at h

