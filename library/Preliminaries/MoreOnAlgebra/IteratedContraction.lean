/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/IteratedContraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Defs

/-!
# Iterated contraction of an exterior algebra by a list of functionals

Contraction `Koszul.contraction φ` of the exterior algebra `⋀(E)` of a module by a functional
`φ : E →ₗ[R] R` lowers the exterior degree by one. Contracting repeatedly, by the successive
entries of a list `l` of functionals, lowers it by the length of `l`. This file introduces that
iterate, `Koszul.listContraction`, and proves the two identities that make it *alternating* in
the list:

* exchanging two adjacent entries of the list negates the iterate, and
* the iterate vanishes when two adjacent entries of the list are equal.

Both come from Mathlib's facts about a single contraction — `CliffordAlgebra.contractLeft_comm`
for the first, `CliffordAlgebra.contractLeft_contractLeft` for the second — and neither follows
from the other: over a ring in which `2` is not invertible the vanishing on a repetition is
strictly stronger than the sign rule it implies.

The point of the alternating property is that it is exactly what
`exteriorPower.alternatingMapLinearEquiv` consumes, so iterated contraction factors through the
exterior power `⋀ⁿ(E*)` of the dual. Mathlib already has the resulting comparison in the shape
`exteriorPower.pairingDual : ⋀ⁿ(E*) →ₗ[R] (⋀ⁿ E)*`, given by the determinant of the matrix of
pairings and bijective for `E` finite free (`exteriorPower.bijective_pairingDual`); what this
file supplies is the contraction-side description of the same pairing, which is the form in which
a composition product on Ext groups presents it.

## Main definitions

* `Koszul.listContraction`: **iterated contraction by the entries of a list of functionals**,
  contracting by the head first.

## Main results

* `Koszul.contraction_contraction_comm`: contraction by two functionals anticommutes.

## Implementation notes

**The head is contracted first.** `Koszul.listContraction (φ :: l)` is
`Koszul.listContraction l` composed *after* `Koszul.contraction φ`. Both conventions give an
alternating iterate, but this one is the one a composition product has: an element of
`Ext¹` acting on `Extⁿ` acts by precomposition with the contraction it names, so a product
`ξ₁ ⋯ ξₙ` contracts by `ξ₁` first.

**Lists rather than tuples.** The two identities are about *adjacent* entries, and adjacency is
what a list exposes: each is stated for a list of the form `l₁ ++ φ :: ψ :: l₂` and proved by
induction on the prefix `l₁`, where the inductive step is that precomposition with a single
contraction commutes with negation. The same statements for a tuple `Fin n → Module.Dual R E`
would need `Equiv.swap` and a reindexing in place of that induction.

## References

* [Stacks Project, Tag 0622](https://stacks.math.columbia.edu/tag/0622)
* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public section

open scoped ExteriorAlgebra

namespace Koszul

universe u v

variable {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]

/-- **Contraction by two functionals anticommutes.** This is
`CliffordAlgebra.contractLeft_comm` named for the Koszul differential. It is the sign rule of the
degree `-1` antiderivations `Koszul.contraction`, and it does not imply that contraction by a
single functional squares to zero. -/
theorem contraction_contraction_comm (φ ψ : Module.Dual R E) (x : ExteriorAlgebra R E) :
    contraction φ (contraction ψ x) = -contraction ψ (contraction φ x) :=
  CliffordAlgebra.contractLeft_comm φ ψ x

/-- **Iterated contraction by the entries of a list of functionals**, contracting by the head
first: `listContraction [φ₁, …, φₙ]` is `contraction φₙ ∘ ⋯ ∘ contraction φ₁`. -/
noncomputable def listContraction :
    List (Module.Dual R E) → ExteriorAlgebra R E →ₗ[R] ExteriorAlgebra R E
  | [] => LinearMap.id
  | φ :: l => (listContraction l).comp (contraction φ)

/-- Iterated contraction by the empty list is the identity. -/
@[simp]
theorem listContraction_nil :
    listContraction ([] : List (Module.Dual R E)) = LinearMap.id := rfl

/-- Iterated contraction by `φ :: l` contracts by `φ` first, then by the entries of `l`. -/
@[simp]
theorem listContraction_cons (φ : Module.Dual R E) (l : List (Module.Dual R E)) :
    listContraction (φ :: l) = (listContraction l).comp (contraction φ) := rfl

/-- `Koszul.listContraction_cons`, evaluated at an element of the exterior algebra. -/
theorem listContraction_cons_apply (φ : Module.Dual R E) (l : List (Module.Dual R E))
    (x : ExteriorAlgebra R E) :
    listContraction (φ :: l) x = listContraction l (contraction φ x) := rfl

end Koszul

end
