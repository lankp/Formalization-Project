/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Tags.Attribute
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# The top degree of a bounded above object of a derived category: definition

For a nonzero object $E$ of $D^-(\mathcal{A})$, the largest degree $i$ with $H^i(E) \neq 0$.  The
API is in `FourierMukai/ForMathlib/Algebra/Homology/DerivedCategory/Sup.lean`.

## Main definitions

* `DerivedCategory.sup`: the supremum of the degrees $i$ with $H^i(E) \neq 0$.

## Implementation notes

The supremum is defined for every object, as an integer; it has a meaning only for a nonzero object
of $D^-(\mathcal{A})$, `DerivedCategory.TStructure.t.minus` in Mathlib.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Definition 3.1.
-/

@[expose] public section

open CategoryTheory Limits

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- **Definition 3.1** (`def:sup_for_abelian_bounded_above`).  The largest degree in which the
cohomology of a nonzero object `E` of $D^-(\mathcal{A})$ does not vanish
(`DerivedCategory.isGreatest_sup`).

Source statement: Let $\mathcal{A}$ be an abelian category.  For a nonzero
$E \in D^-(\mathcal{A})$,
$\operatorname{sup}(E):=\max\{i\in\mathbb{Z}: H^i(E)\neq 0\}$. -/
@[paper Lan26k "def:sup_for_abelian_bounded_above"]
noncomputable def sup (E : DerivedCategory C) : ℤ :=
  sSup {i | ¬ IsZero ((homologyFunctor C i).obj E)}

end DerivedCategory
