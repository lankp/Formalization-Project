/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechToCohomology/DegreeOneFlasqueVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Topology.Sheaves.Flasque
import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Injective sheaves of abelian groups are flasque

## Main results

* `isFlasque_of_injective`: an injective sheaf of abelian groups on a space is flasque, where the
  universe of the space and that of the groups are independent.

## References

* [Stacks, Tag 09SX](https://stacks.math.columbia.edu/tag/09SX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe uX v w

namespace DCAG.Cohomology.CechOne

variable {X : TopCat.{uX}}

/-- **An injective sheaf of abelian groups is flasque.** -/
@[sga "4 V 4.6" "special case"]
theorem isFlasque_of_injective (F : TopCat.Sheaf AddCommGrpCat.{v} X) [Injective F] :
    F.IsFlasque where
  epi i := (AddCommGrpCat.epi_iff_surjective _).2 <|
    DCAG.Cohomology.InjectiveRestriction.injective_abelian_restriction_surjective F (leOfHom i.unop)

end DCAG.Cohomology.CechOne
