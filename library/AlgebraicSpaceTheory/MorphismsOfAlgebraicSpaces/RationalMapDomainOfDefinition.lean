/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/RationalMapDomainOfDefinition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RationalMaps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparatedEqualizer
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedFactorThroughClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints
public import Preliminaries.Tags.StacksAttribute

/-!
# The domain of definition of a rational map of algebraic spaces

Let `X` and `Y` be algebraic spaces over a scheme `S` contained in a big fppf site, with `X`
reduced and `Y` separated over `S`. A rational map `φ` from `X` to `Y` is a class of morphisms
defined on dense open subspaces of `X`, and the open subspace `U ⊆ X` whose point set is the
domain of definition of Stacks 0EMQ carries exactly one morphism `U ⟶ Y` representing `φ`.

## Main results

* `AlgebraicGeometry.Space.isOpenSubspace_inf`: the intersection of two open subspaces of an
  algebraic space is an open subspace.

## Implementation notes

Two representatives agree on the intersection of their domains: that intersection is an open
subspace, reduced because `X` is, and the common dense open subspace on which the two
representatives agree is dense in it, so Stacks 084N —
`AlgebraicGeometry.Space.eq_of_eq_on_of_schemeTheoreticImageSubfunctor_eq_top` — applies once
the scheme-theoretic closure of that dense open subspace is known to be everything. The latter
is Stacks 03JJ: the scheme-theoretic image is a closed subspace whose point set contains a
dense set, hence is all points, and a closed subspace of a reduced algebraic space with all
points is the whole space. The same argument gives the uniqueness clause on `U` itself.

The representatives are glued without any fpqc descent. Choosing for each point of a scheme
atlas of `U` a representative defined there gives a family of open subspaces of `U`, indexed in
the universe of the site's schemes by `AlgebraicGeometry.Space.pointsToScheme`, whose point
sets cover; by Stacks 03BZ it is a Zariski covering, so the inclusion of the supremum `V` of the
family is locally surjective and `V` sheafifies to everything. On `V` the glued morphism is
defined section by section, which is legitimate because the representatives agree, and it
extends uniquely to `U` by `CategoryTheory.Subfunctor.sheafifyLift`, `Y` being a sheaf. Adding
one further member for an arbitrary fixed representative makes the glued morphism visibly
represent `φ`.

## References

* [Stacks Project, Tag 03JJ](https://stacks.math.columbia.edu/tag/03JJ)
* [Stacks Project, Tag 084N](https://stacks.math.columbia.edu/tag/084N)
* [Stacks Project, Tag 0EMQ](https://stacks.math.columbia.edu/tag/0EMQ)
* [Stacks Project, Tag 0EMR](https://stacks.math.columbia.edu/tag/0EMR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The intersection of two open subspaces is an open subspace. -/
theorem isOpenSubspace_inf (hX : IsAlgebraicSpace B S hS X) (V W : Subfunctor X)
    (hV : IsOpenSubspace B S hS V) (hW : IsOpenSubspace B S hS W) :
    IsOpenSubspace B S hS (V ⊓ W) := by
  set P := openSubspaceOfPoints B S hS X
      (Set.range (pointsMap B S hS V.toFunctor V.ι) ∩
        Set.range (pointsMap B S hS W.toFunctor W.ι)) with hPdef
  have hPopen : IsOpenSubspace B S hS P :=
    isOpenSubspace_openSubspaceOfPoints B S hS hX _
      ((isOpen_range_pointsMap_of_isOpenImmersion B S hS V.ι hV.2).inter
        (isOpen_range_pointsMap_of_isOpenImmersion B S hS W.ι hW.2))
  have hPV : P ≤ V := by
    refine le_of_range_pointsMap_ι_subset B S hS hV ?_
    rw [hPdef, range_pointsMap_ι_openSubspaceOfPoints]
    exact Set.inter_subset_left
  have hPW : P ≤ W := by
    refine le_of_range_pointsMap_ι_subset B S hS hW ?_
    rw [hPdef, range_pointsMap_ι_openSubspaceOfPoints]
    exact Set.inter_subset_right
  have hle : V ⊓ W ≤ P := by
    refine le_of_range_pointsMap_ι_subset B S hS hPopen ?_
    rw [hPdef, range_pointsMap_ι_openSubspaceOfPoints]
    rintro x ⟨p, rfl⟩
    refine ⟨⟨pointsMap B S hS _ (Subfunctor.homOfLe (inf_le_left : V ⊓ W ≤ V)) p, ?_⟩,
      ⟨pointsMap B S hS _ (Subfunctor.homOfLe (inf_le_right : V ⊓ W ≤ W)) p, ?_⟩⟩ <;>
    rw [← pointsMap_comp_apply, Subfunctor.homOfLe_ι]
  rwa [le_antisymm hle (le_inf hPV hPW)]

end AlgebraicGeometry.Space

end
