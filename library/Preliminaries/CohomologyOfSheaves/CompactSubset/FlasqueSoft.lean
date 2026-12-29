/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/FlasqueSoft.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Separation.Regular
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.CohomologyOfSheaves.CompactSubset.SubsetSectionsOfCoeff
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The restriction of a flasque sheaf to a quasi-compact separated subset is soft

Let `X` be a topological space, let `Z ⊆ X` be a quasi-compact subset any two distinct points of
which have disjoint open neighbourhoods in `X`, and let `F` be a flasque sheaf of abelian groups
on `X`. This file proves that the restriction `F|_Z` — the inverse image of `F` along the
inclusion `Z → X` — is a soft sheaf on `Z`, and hence, `Z` being compact Hausdorff, is right
acyclic for global sections.

This gives the vanishing `H^p(Z, I|_Z) = 0` for `p > 0` and `I` injective which the
positive-degree half of [Stacks, Tag 09V3] needs, and which [Stacks, Tag 09V5] uses to compute
the cohomology of the fibre of a proper map. The Stacks proof of the vanishing goes through Čech
cohomology on a compact Hausdorff space ([Stacks, Tag 09V2]); softness replaces that, and needs
no Čech theory.

## Main results

* `DCAG.Topology.isFlasque_of_injective`: an injective abelian sheaf is flasque, so the two
  results above apply to injective sheaves.

## Implementation notes

The proof of softness does not use the degree-zero comparison of
`library/Preliminaries/CohomologyOfSheaves/CompactSubset/SubsetSectionsOfCoeff.lean` for closed
subsets of `Z`, which would require transporting the inverse image along a subset of a subset.
It works directly with the ambient space: a section of `F|_Z` on an open `W` of `Z` is, near
every point of a closed `K ⊆ W`, induced by a section of `F` on an ambient open
(`DCAG.Topology.exists_ambient_repr_of_subset`); those ambient sections glue over a
neighbourhood of the compact image of `K` in `X`
(`DCAG.Topology.exists_opens_glue_of_isCompact_of_pairwiseSeparated`); flasqueness of `F`
extends the glued section to the whole of `X`; and the global section of `F|_Z` it induces agrees
with the original one on a neighbourhood of `K`, because their germs agree there.

So flasqueness is used only once, and only on `X`. No normality of `Z` and no shrinking of covers
inside `Z` is needed: all of the shrinking happens in `X`, inside the gluing lemma.

The identities on germs are applied as terms rather than by `rw`; see the implementation notes of
`library/Preliminaries/SheavesOnSpaces/Functors/Pullback/SectionsAndStalks.lean` for why.

## References

* [Stacks Project, Tag 09V3](https://stacks.math.columbia.edu/tag/09V3)
* [Stacks Project, Tag 09V5](https://stacks.math.columbia.edu/tag/09V5)
* [Stacks Project, Tag 01EA](https://stacks.math.columbia.edu/tag/01EA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat
open scoped AlgebraicGeometry

namespace DCAG.Topology

universe w w' v u

noncomputable section

variable {X : TopCat.{u}}

/-- An injective sheaf of abelian groups is flasque, by [Stacks, Tag 01EA]. The coefficient
universe is independent of the space's. -/
@[sga "4 V 4.6" "special case"]
theorem isFlasque_of_injective (F : X.Sheaf AddCommGrpCat.{v}) [Injective F] :
    TopCat.Sheaf.IsFlasque F :=
  ⟨fun {_ _} i ↦ (AddCommGrpCat.epi_iff_surjective _).2
    (DCAG.Cohomology.InjectiveRestriction.injective_abelian_restriction_surjective
      F (leOfHom i.unop))⟩

end

end DCAG.Topology

end
