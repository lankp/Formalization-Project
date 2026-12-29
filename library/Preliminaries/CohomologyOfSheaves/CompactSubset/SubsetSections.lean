/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/SubsetSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Preliminaries.CohomologyOfSheaves.CompactSubset.CompactSections
public import SchemeTheory.MoreOnGroupoidSchemes.SectionsOnIntersection
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sections of a sheaf of sets along a quasi-compact separated subset

Let `X` be a topological space and let `Z ⊆ X` be a quasi-compact subset any two distinct points
of which have disjoint open neighbourhoods in `X`. For a sheaf of sets `F` on `X` this file proves
that the canonical map

`colim_{U ⊇ Z open} F(U) ⟶ Γ(Z, F|_Z)`

is a bijection, where `F|_Z` is the inverse image of `F` along the inclusion `Z → X`. This is the
degree-zero half of [Stacks, Tag 09V3] for sheaves of sets, the form in which it is used by
[Stacks, Tag 0D90] and by the proper base change theorem [Stacks, Tag 09V5].

## Main definitions

* `DCAG.Topology.OpenNhdsSet` is the category of open neighbourhoods of a subset, ordered by
  inclusion; it is cofiltered.
* `DCAG.Topology.restrictTypeToSubset` is the inverse image of `F` on `Z` with its subspace
  topology.
* `DCAG.Topology.neighborhoodSectionRestriction` restricts a section on a neighbourhood of `Z`
  to `Z`, through the unit of the inverse-image/direct-image adjunction.

## Implementation notes

The separation hypothesis is [Stacks, Tag 09V3]'s own — distinct points of `Z` are separated by
disjoint opens of `X` — rather than Hausdorffness of `X`, because that is what its application in
[Stacks, Tag 09V5] can supply: there `Z` is the fibre of a *separated* map, which satisfies it by
[Stacks, Tag 0CY2] (3) with no assumption on the ambient space.

The whole argument is carried out in the classical germ model of the inverse image,
`GermPullback.sheaf`: a section of `F|_Z` over `V ⊆ Z` is a function `V → Germs F` which is
locally the family of germs of a single ambient section. The comparison
`DCAG.GermPullbackComparison.pullbackToGerm` of that model with `TopCat.Sheaf.pullback` is
an isomorphism, and
`DCAG.Topology.pullbackToGerm_neighborhoodSectionRestriction` identifies the canonical
restriction map with the passage to germs. Working in the germ model is what makes the two
halves of the proof the two statements of
`library/Preliminaries/CohomologyOfSheaves/CompactSubset/CompactSections.lean`: injectivity is
`exists_opens_restrict_eq_of_germ_eqOn` (sections with the same germs along `Z` agree on a
neighbourhood of `Z`) and surjectivity is `exists_opens_glue_of_isCompact_of_pairwiseSeparated`
(local ambient sections representing the germ family can be shrunk and glued).

Everything is stated for a bundled space `X : TopCat.{u}`; for a space given as a type with a
topology, apply the results to `TopCat.of X`.

## References

* [Stacks Project, Tag 09V3](https://stacks.math.columbia.edu/tag/09V3)
* [Stacks Project, Tag 0D90](https://stacks.math.columbia.edu/tag/0D90)
* [SGA 4, Expose V bis, 4.1.3]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.GermPullbackComparison (pullbackToGerm pullbackToGerm_unit pullbackToGerm_isIso)

namespace DCAG.Topology

universe u

variable {X : TopCat.{u}}

/-- Open neighbourhoods of a subset, ordered by inclusion. -/
abbrev OpenNhdsSet (Z : Set X) :=
  ObjectProperty.FullSubcategory ((fun U : Opens X ↦ Z ⊆ U) : ObjectProperty (Opens X))

/-- The inclusion of the category of open neighbourhoods of `Z` into all open sets. -/
def openNhdsSetInclusion (Z : Set X) : OpenNhdsSet Z ⥤ Opens X :=
  ObjectProperty.ι ((fun U : Opens X ↦ Z ⊆ U) : ObjectProperty (Opens X))

/-- Open neighbourhoods are cofiltered: intersections give common refinements. -/
instance openNhdsSet_isCofiltered (Z : Set X) : IsCofiltered (OpenNhdsSet Z) where
  nonempty := ⟨⟨⊤, Set.subset_univ Z⟩⟩
  cone_objs U V := ⟨⟨U.obj ⊓ V.obj, fun _ hx ↦ ⟨U.property hx, V.property hx⟩⟩,
    ObjectProperty.homMk (homOfLE inf_le_left),
    ObjectProperty.homMk (homOfLE inf_le_right), trivial⟩
  cone_maps {U _} _ _ := ⟨U, 𝟙 U, ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

end DCAG.Topology

end
