/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechToCohomology/DegreeOneFlasqueVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.InjectiveVanishing
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Degree-one Čech vanishing for flasque and injective sheaves of abelian groups

Tag 09SZ gives the vanishing of positive-degree Čech cohomology of a flasque sheaf of abelian
groups, and tag 01EP the same for an injective sheaf of modules.  Both are stated for a cover
whose index type lies in the *same* universe as the sheaf's values: the Čech complex of
`DCAG.Cohomology.FlasqueCech` is assembled from products indexed by tuples of indices, and a
product of groups in `Type v` indexed by a type in `Type w` only lands in `Type v` when `w ≤ v`.

The degree-one statement, however, needs no such restriction, and the consumers in tag 01EQ
quantify over an index type in an unrelated universe.  This file removes the restriction, in
the hand-rolled cochain language of tag 01FJ (`CechCochains.Cochain`, `CechCochains.cechD`), by
`ULift`ing the sheaf's values into a universe large enough to contain the index type: the
cover index type is then replaced by `ULift I`, which *does* lie in that universe, and the
round trip `ULift.down ∘ ULift.up` is the identity on the nose, so no cocycle correction term
is needed.

## Main results

* `DCAG.Cohomology.CechOne.isFlasque_of_injective`: an injective sheaf of abelian groups is
  flasque, with the space's universe independent of the sheaf's.

## Implementation notes

All element-level manipulation is phrased on the plain presheaf `uliftPresheaf F` rather than on
`(uliftSheaf F).presheaf`.  The two are equal by `rfl` (`uliftSheaf_presheaf`), but
`TopCat.Sheaf` is a semireducible `def` wrapping
`CategoryTheory.Sheaf (Opens.grothendieckTopology X)`, and `rw` builds its motive at
`instances` transparency, so a term mentioning the *sheaf* blocks
rewriting.  For the same reason the solution produced by `exists_sum_res_eq` is restated at
`uliftPresheaf F` before use, and the steps that would need a motive across that boundary are
done in term mode, where checking happens at default transparency.

## References

* [Stacks, Tag 09SZ](https://stacks.math.columbia.edu/tag/09SZ)
* [Stacks, Tag 01EP](https://stacks.math.columbia.edu/tag/01EP)
* [Stacks, Tag 01EQ](https://stacks.math.columbia.edu/tag/01EQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.Basis (res res_id res_res res_zero res_sum res_zsmul)
open DCAG.Cohomology.CechSheaf (inter_le_reindex exists_sum_res_eq)
open DCAG.CategoryTheory.CechComplex (inter inter_eq_iInf)

universe uX v w

namespace DCAG.Cohomology.CechOne

variable {X : TopCat.{uX}}

/-! ### The vanishing -/

/-- **An injective sheaf of abelian groups is flasque.**  The space's universe is independent
of the sheaf's universe of values, unlike
`DCAG.Cohomology.AbelianVanishing.isFlasque_of_injective`, which pins them equal.  Kept a
plain theorem rather than an instance, so that importing this file adds no second global
`IsFlasque` instance competing with that one. -/
@[sga "4 V 4.6" "special case"]
theorem isFlasque_of_injective (F : TopCat.Sheaf AddCommGrpCat.{v} X) [Injective F] :
    F.IsFlasque := by
  constructor
  intro U V i
  rw [AddCommGrpCat.epi_iff_surjective]
  exact DCAG.Cohomology.InjectiveRestriction.injective_abelian_restriction_surjective
    F (leOfHom i.unop)

end DCAG.Cohomology.CechOne
