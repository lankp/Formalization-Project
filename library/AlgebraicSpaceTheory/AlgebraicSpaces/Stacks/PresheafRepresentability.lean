/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/PresheafRepresentability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import Preliminaries.Categories.FiberedCategory.CategoryOfElements
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoids.Split
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibreRestrict
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# The fibre of a morphism over a point

Let `a : F ⟶ G` be a morphism of presheaves over `S` and `β : h_U ⟶ G`.  The fibre of `a`
over `β` is a presheaf over `U`.

## Main results

* `Space.isAlgebraicSpace_fibreOfSection`: if the fibre product of `β` and `a` is an algebraic space
  over `S`, then the fibre is an algebraic space over `U`.

## References

* [Stacks Project, Tag 02X2](https://stacks.math.columbia.edu/tag/02X2)
* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
* [Stacks Project, Tag 0458](https://stacks.math.columbia.edu/tag/0458)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.OverShriek Opposite

namespace AlgebraicGeometry

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace Space

/-- If the fibre product of `β : h_U ⟶ G` and `a : F ⟶ G` is an algebraic space over `S`, then the
fibre of `a` over `β` is an algebraic space over `U`. -/
theorem isAlgebraicSpace_fibreOfSection (U : BigFppfOver B S hS)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (a : F ⟶ G)
    (β : yoneda.obj (Over.mk U.hom) ⟶ G)
    (hβ : IsAlgebraicSpace B S hS (pullback β a)) :
    IsAlgebraicSpace B U.left.1 U.left.2 (fibreOfSection U.hom a β) := by
  have hrestrict := (IsPullback.of_hasPullback β a).map (relocalizeRestrict U.hom)
  have hpaste := (IsPullback.of_hasPullback
    ((relocalizeRestrict U.hom).map (pullback.fst β a))
    (pointOfSection U.hom (𝟙 (yoneda.obj (Over.mk U.hom))))).paste_horiz hrestrict.flip
  rw [← pointOfSection_eq U.hom β] at hpaste
  refine isAlgebraicSpace_of_iso B U.left.1 U.left.2
    (hpaste.isoIsPullback _ _ (isPullback_fibreOfSectionι U.hom a β)) ?_
  exact isAlgebraicSpace_pullback B U.left.1 U.left.2 _ _
    (isAlgebraicSpace_relocalizeRestrict B U.left.1 S U.left.2 hS U.hom _ hβ)
    (isAlgebraicSpace_yoneda B U.left.1 U.left.2 (Over.mk (𝟙 U.left)))
    (isAlgebraicSpace_relocalizeRestrict B U.left.1 S U.left.2 hS U.hom _
      (isAlgebraicSpace_yoneda B S hS (Over.mk U.hom)))

end Space

end AlgebraicGeometry
