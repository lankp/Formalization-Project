/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/SingleDegreeRankOpenInt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SingleDegreeRankOpenUniversal
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import SchemeTheory.Descent.QuasiCoherent.GaloisDescentEquivalence

/-!
# The single-degree rank locus at an integer rank

[Stacks 0BDK] prescribes the degree `i` and the rank `r` as **integers**, while finite local
freeness of a fixed rank is stated at a natural number. This file states and proves the tag at an
arbitrary integer rank.

For `r ≥ 0` nothing changes. For `r < 0` no sheaf of modules on a nonempty scheme is locally free
of rank `r`, so the asserted open subscheme is the empty one, and the rank clause has to be read
the way it is stated — as a condition at each point: "every point has a neighbourhood on which the
sheaf is free of rank `r`". That reading is vacuous on the empty scheme, which is exactly what
makes the empty open subscheme satisfy both of the tag's descriptions, and makes the universal
property hold: a morphism `f : Y ⟶ X` factors through the empty open subscheme if and only if `Y`
is empty, and `Lf^* E` is a locally free module of rank `r < 0` placed in degree `i` if and only
if `Y` is empty.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isZero_of_isEmpty`: a sheaf of modules on an empty scheme is
  zero.

## Implementation notes

*Why the rank clause is read pointwise.* The source's clause is "`H^i(E|_U)` is a locally free
`𝒪_U`-module of rank `r`", which is by definition a condition at every point of `U`. At a natural
rank the pointwise reading and the global one agree — this is proved as part of the non-negative
case, using that `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFreeOfRank` is itself a
pointwise condition and so is vacuous on an empty scheme — so nothing is weakened for `r ≥ 0` and
nothing is invented for `r < 0`.

*The empty scheme.* `DCAG.Descent.modules_hom_subsingleton_of_isEmpty` says a morphism of sheaves
of modules on an empty scheme is unique; so the identity is zero and every such sheaf is zero,
which is what makes an object of the derived category over an empty scheme concentrated in any
prescribed degree.

*The uniqueness.* `opens_eq_of_factorsThrough_iff` isolates the argument: description (2) applied
to the inclusion of either candidate puts each inside the other. It uses only description (2), so
it is independent of how the rank clause is read.

## References

* [The Stacks Project, Lemma 36.31.3 (0BDK)](https://stacks.math.columbia.edu/tag/0BDK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance 10000] HasDerivedCategory.standard

variable {X : Scheme.{u}}

/-! ### Sheaves of modules on an empty scheme -/

/-- **A sheaf of modules on an empty scheme is zero.** There is only one morphism between any two
such sheaves (`DCAG.Descent.modules_hom_subsingleton_of_isEmpty`), so the identity is zero. -/
theorem isZero_of_isEmpty {Z : Scheme.{u}} [IsEmpty Z] (F : Z.Modules) : IsZero F :=
  (IsZero.iff_id_eq_zero F).2
    ((DCAG.Descent.modules_hom_subsingleton_of_isEmpty F F).elim _ _)

end AlgebraicGeometry.Scheme.Modules

end
