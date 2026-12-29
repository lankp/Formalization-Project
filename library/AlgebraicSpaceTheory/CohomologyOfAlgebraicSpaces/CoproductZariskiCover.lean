/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/CoproductZariskiCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CoproductClopenSubspaces
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FinitePresentationSliceGlueing.SubterminalRestriction
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.MayerVietorisSquare
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoproductQuasiCompact
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteTypeStackSmall
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCoverAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrictProduct
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeLocalCriteria
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactZariskiLocalTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ZariskiCover
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import Mathlib.CategoryTheory.Comma.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableOpenSubspace
public import SchemeTheory.TopologiesOnSchemes.BigFppfOverTypeSheafification
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationSliceGlueing.FppfMayerVietoris

/-!
# Zariski coverings produced by a coproduct

`AlgebraicGeometry.Space.IsZariskiCover` is the covering hypothesis of the glueing lemma
`AlgebraicGeometry.Space.glueHom_of_isZariskiCover`, whose target may be an arbitrary sheaf and
in particular an algebraic space. This file produces Zariski coverings out of coproducts.

The general statement is that the ranges of the legs of a coproduct cofan of fppf sheaves form
a Zariski covering of the vertex. Its two-member, representable case reads: the images of the
two coproduct inclusions `yoneda.map coprod.inl` and `yoneda.map coprod.inr` form a Zariski
covering of `yoneda.obj (U ⨿ W)` for a binary coproduct `U ⨿ W` taken in the big fppf category
over `S`.

## Main definitions

There are no new definitions; the covering family is
`AlgebraicGeometry.Space.rangePair` applied to the two coproduct inclusions.

## Main results

* `AlgebraicGeometry.Space.isZariskiCover_range_cofan_inj`: the ranges of the legs of a
  coproduct cofan of fppf sheaves, each of whose summands is an algebraic space over `S`, are a
  Zariski covering of the vertex.

## Implementation notes

The geometric content is supplied by results already in the library: the pieces of a coproduct
of algebraic spaces are open subspaces
(`AlgebraicGeometry.Space.isOpenSubspace_range_cofan_inj`), the legs of a coproduct cofan of
sheaves are jointly locally surjective
(`CategoryTheory.Sheaf.isLocallySurjective_sigmaDesc_of_range_le`), and two jointly surjective
open immersions onto an object of the site generate a covering sieve
(`AlgebraicGeometry.FinitePresentationSpacesOver.ofTwoArrows_mem_topology`). What is new is
their assembly, and the representable two-member case.

## References

* [Stacks Project, Tag 02YY](https://stacks.math.columbia.edu/tag/02YY)
* [Stacks Project, Tag 040T](https://stacks.math.columbia.edu/tag/040T)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

section Cofan

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} {F : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
  {P : Sheaf (BigFppfOver.topology B S hS) (Type u)}

/-- **The ranges of the legs of a coproduct cofan of fppf sheaves are a Zariski covering of the
vertex.** Each range is an open subspace by
`AlgebraicGeometry.Space.isOpenSubspace_range_cofan_inj`, and the map out of the presheaf
coproduct of the ranges is locally surjective by
`CategoryTheory.Sheaf.isLocallySurjective_sigmaDesc_of_range_le`, every range containing the
range of the corresponding leg by definition. -/
theorem isZariskiCover_range_cofan_inj (ι : ∀ i, F i ⟶ P) (hP : IsColimit (Cofan.mk P ι))
    (hF : ∀ i, IsAlgebraicSpace B S hS (F i).obj) :
    IsZariskiCover B S hS I fun i ↦ Subfunctor.range (ι i).hom :=
  ⟨fun i ↦ isOpenSubspace_range_cofan_inj ι hP i (hF i),
    CategoryTheory.Sheaf.isLocallySurjective_sigmaDesc_of_range_le _ ι hP
      (fun i ↦ (Subfunctor.range (ι i).hom).ι) fun i ↦ by rw [Subfunctor.range_ι]⟩

end Cofan

end AlgebraicGeometry.Space

end
