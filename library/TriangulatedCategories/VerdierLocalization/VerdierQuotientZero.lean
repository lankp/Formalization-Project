/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Ring
public import Preliminaries.DerivedCategories.Quotient
public import Preliminaries.Tags.Attribute

/-!
# The objects that become zero in a Verdier quotient

Let `P` be a triangulated subcategory of a triangulated category `C`, closed under direct summands.
An object of `C` is zero in the Verdier quotient `C/P` if and only if it lies in `P`.

## Main results

* `CategoryTheory.ObjectProperty.isZero_trW_Q_obj_iff`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 2.1 (2).
* [Stacks Project, Tag 05RL](https://stacks.math.columbia.edu/tag/05RL)
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- **Lemma 2.1** (`lem:preliminaries-verdier`), (2): an object is zero in the Verdier quotient by a
triangulated subcategory `P` closed under direct summands if and only if it lies in `P`
([Stacks, Tag 05RL], AxiomMath's
`CategoryTheory.ObjectProperty.isLeast_trW_kernel_and_kernel_eq_self`).

Source statement: "Suppose that $\mathcal{K}$ is thick. Then an object $B \in \mathcal{D}$ satisfies
$Q(B) \cong 0$ if, and only if, $B \in \mathcal{K}$." -/
@[paper Lan26m "lem:preliminaries-verdier-object"]
theorem isZero_trW_Q_obj_iff (P : ObjectProperty C) [P.IsTriangulated] [P.IsStableUnderRetracts]
    (X : C) : IsZero (P.trW.Q.obj X) ↔ P X :=
  have := IsSaturated.of_isStableUnderRetracts (P := P)
  Iff.of_eq (congrFun (isLeast_trW_kernel_and_kernel_eq_self.2 P P.trW.Q) X)

end CategoryTheory.ObjectProperty
