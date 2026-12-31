/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/IteratedContraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Defs

/-!
# Iterated contraction of an exterior algebra

The contraction of the exterior algebra of a module `E` by a functional lowers the degree by one.
This file composes the contractions by the entries of a list of functionals.

## Main definitions

* `Koszul.listContraction`: the iterated contraction, which begins with the head of the list.

## Main results

* `Koszul.contraction_contraction_comm`: the contractions by two functionals anticommute.

## References

* [Stacks Project, Tag 0622](https://stacks.math.columbia.edu/tag/0622)
* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public section

open scoped ExteriorAlgebra

namespace Koszul

universe u v

variable {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]

/-- The contractions by two functionals anticommute. -/
theorem contraction_contraction_comm (φ ψ : Module.Dual R E) (x : ExteriorAlgebra R E) :
    contraction φ (contraction ψ x) = -contraction ψ (contraction φ x) :=
  CliffordAlgebra.contractLeft_comm φ ψ x

/-- The iterated contraction by the entries of a list of functionals. For `[φ₁, …, φₙ]` it is
`contraction φₙ ∘ ⋯ ∘ contraction φ₁`. -/
noncomputable def listContraction :
    List (Module.Dual R E) → ExteriorAlgebra R E →ₗ[R] ExteriorAlgebra R E
  | [] => LinearMap.id
  | φ :: l => (listContraction l).comp (contraction φ)

/-- The iterated contraction by the empty list is the identity. -/
@[simp]
theorem listContraction_nil :
    listContraction ([] : List (Module.Dual R E)) = LinearMap.id := rfl

/-- The iterated contraction by `φ :: l` is the contraction by `φ` followed by that by `l`. -/
@[simp]
theorem listContraction_cons (φ : Module.Dual R E) (l : List (Module.Dual R E)) :
    listContraction (φ :: l) = (listContraction l).comp (contraction φ) := rfl

/-- The iterated contraction by `φ :: l`, on an element of the exterior algebra. -/
theorem listContraction_cons_apply (φ : Module.Dual R E) (l : List (Module.Dual R E))
    (x : ExteriorAlgebra R E) :
    listContraction (φ :: l) x = listContraction l (contraction φ x) := rfl

end Koszul

end
