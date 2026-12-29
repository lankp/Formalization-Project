/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RankDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
import Preliminaries.Tags.StacksAttribute

/-!
# The rank decomposition of a finite locally free sheaf of modules

Let `(X, O_X)` be a ringed space all of whose structure stalks `O_{X, x}` are nonzero and let
`E` be a finite locally free sheaf of `O_X`-modules. The rank of `E` is then a locally constant
`ℕ`-valued function on `X`, so the loci `X_i = {x | rank_E x = i}` are open and closed and
partition `X`, and `E` is finite locally free of rank `i` on `X_i`. This is the disjoint union
decomposition `X = X_0 ⨿ X_1 ⨿ X_2 ⨿ …` of [Stacks, Tag 0B37].

## Main definitions

* `DCAG.SheafOfModules.finiteLocallyFreeRank`: the rank of a finite locally free sheaf of
  modules as a locally constant `ℕ`-valued function. It is the `Cardinal`-valued rank of
  [Stacks, Tag 01C9] read as a natural number, which loses nothing because a finite locally
  free sheaf has finite local bases.

## Implementation notes

The rank is `LocallyFreeRank.locallyFreeRank` composed with `Cardinal.toNat`. Its
specification is `finiteLocallyFreeRank_eq_card`, which pins the value at a point of a
trivialising open against the cardinality of that trivialisation's index type; that is the only
property of the rank used below, and it determines it.

The last clause is proved for an arbitrary open `Y` on which the rank is constant rather than
for `rankStratum` itself. Keeping `Y` an opaque variable is what makes the proof elaborate:
unfolding `rankStratum` exposes the choice of a rank function inside
`LocallyFreeRank.locallyFreeRank`, and a definitional unfolding of a membership in `Y` then
unfolds that choice.

Freeness on `Y` is stated as the existence of a free presentation on a neighbourhood of each
point of `Y` rather than as `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank` of the
restriction `E.over Y`. The two say the same thing, because the opens of the open subspace `Y`
are exactly the opens of the ambient space contained in `Y`; the form used here needs only the
restriction of a free presentation along an inclusion of opens, `freeIsoOverMap`, and not the
transport of local generators data across the comparison of the slice site over `Y` with the
iterated slice sites above it.

The members of a trivialising family for `E` which miss `Y` are irrelevant here, because the
statement is pointwise on `Y`; the member through a given point of `Y` cuts `Y` in an open on
which `E` is free, and the index type of that presentation computes the rank at the point.

The rest of [Stacks, Tag 0B37] — the exact structure on `Vect(X)` and its `K`-group, the rank
homomorphism `K_0(Vect(X)) → Map_cont(X, Z)`, the invertible sheaf `det(E)` which is
`⋀^i(E|_{X_i})` on `X_i`, and `det : K_0(Vect(X)) → Pic(X)` — is in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RankDeterminant`, whose
`DCAG.SheafOfModules.rank_and_determinant_of_vect` carries the tag and bundles this
decomposition with the rest.

## References

* [Stacks Project, Tag 0B37](https://stacks.math.columbia.edu/tag/0B37)
* [Stacks Project, Tag 01C9](https://stacks.math.columbia.edu/tag/01C9)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

universe u v w

namespace DCAG.SheafOfModules

section RingedSpace

variable {X : TopCat.{u}} {O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  (F : _root_.SheafOfModules.{u} (LocallyFreeRank.toRingSheaf X O))
  (hO : LocallyFreeRank.StalksNontrivial X O)
  [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F]

/-- The rank of a finite locally free sheaf of modules on a ringed space whose structure stalks
are all nonzero, as a locally constant function with values in `ℕ`. It is the `Cardinal`-valued
rank of [Stacks, Tag 01C9] read as a natural number. -/
@[sga "6 I 6.0"]
noncomputable def finiteLocallyFreeRank : LocallyConstant X ℕ :=
  (LocallyFreeRank.locallyFreeRank F hO).map Cardinal.toNat

/-- The rank at a point of a member of a local-generator presentation is the cardinality of that
member's index type. This is the full specification of `finiteLocallyFreeRank`. -/
theorem finiteLocallyFreeRank_eq_card
    (q : _root_.SheafOfModules.LocalGeneratorsData.{u} F) (hq : q.IsLocallyFreeData)
    (i : q.I) (x : X) (hx : x ∈ q.X i) :
    finiteLocallyFreeRank F hO x = Nat.card (q.generators i).I := by
  have h := LocallyFreeRank.locallyFreeRank_eq_mk_generators F hO q hq i x hx
  change Cardinal.toNat (LocallyFreeRank.locallyFreeRank F hO x) = _
  rw [h, Nat.card]

end RingedSpace

end DCAG.SheafOfModules

end
