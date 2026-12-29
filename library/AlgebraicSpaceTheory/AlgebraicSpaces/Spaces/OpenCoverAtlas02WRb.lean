/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenCoverAtlas02WRb.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoveringSieveSurjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCoverSpace
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation.Surjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiGluingInSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SiteGluingBySize

/-!
# Gluing algebraic spaces along an open covering, with no bound on the index type

`StacksFrontier.AlgebraicGeometry.Spaces.OpenCoverAtlas02WR` proves Stacks 02WR for an index type
carrying `#I < B.cutoff.ord.cof`. That bound is not part of the source, and it is not needed for
the atlas clause; it is inherited from
`AlgebraicGeometry.Space.isRepresentable_of_locally_covering`, which puts the glued scheme into
the site by bounding the number of charts. This file removes it, using instead the size-based
gluing step `AlgebraicGeometry.Space.isRepresentable_of_locally_covering_of_le_power`, whose
hypothesis is a uniform bound on the charts.

Two observations do it. First, a covering family may be *thinned* before it is glued: the
coproduct `G` is assumed to be an algebraic space, so it has a chart `U`, and the members whose
traces on `U` already cover `U` still cover `G`, because the chart is locally surjective. The
affine opens of `U` refine that trace covering, so the thinned family is indexed by a type of
cardinality at most `size U` -- a bound by `B.cutoff`, which is what the size-based gluing step
consumes, and not by `B.cutoff.ord.cof`, which is what the old one needed. Second, the charts of
both glued objects are uniformly bounded by a single object of the site:

* for the covering map, the charts are open subschemes of the test object `V`;
* for the diagonal, the charts are the base changes `T ×_G Fᵢ` of the members along the single
  object `T` of the site representing `(V ×_F W) ×_F G`, so they are open subschemes of `T`.

`T` exists because `G` has a representable diagonal and both `V ×_F G` and `W ×_F G` are
representable -- the latter by the covering-map clause, which is therefore proved first.

## Main definitions

No new definitions are introduced.

## Main results

* `AlgebraicGeometry.Space.isLocallySurjective_of_presheaf_surjective_etale`: a surjective étale
  chart is locally surjective. This is Stacks 05VM with its single morphism property assembled
  from the two carried by `AlgebraicGeometry.IsAlgebraicSpace.exists_atlas`.

## Implementation notes

The source states 02WR for an arbitrary index type, so the generality is needed here. It is
supplied upstream: `AlgebraicGeometry.Space.sheafify_iSup_range_hom_of_isColimit` and
`AlgebraicGeometry.Space.exists_mem_range_snd_of_sheafify_iSup` state the covering input at an
arbitrary index universe, the second with the covering hypothesis in place of the colimit,
which is all its proof uses.

The diagonal clause no longer uses that the members are algebraic spaces. Its charts used to be
the fibre products `Aᵢ ×_{Fᵢ} Bᵢ`, which need the diagonal of the member to be representable and
whose size is governed by that diagonal, so they admit no bound in terms of `V` and `W`: a fibre
product over an algebraic space is not a fibre product of schemes, and
`AlgebraicGeometry.Scheme.size_pullback_le` does not apply to it. Taking the charts to be
`T ×_G Fᵢ` instead replaces the member's diagonal by the diagonal of `G` and bounds every chart
by `T` at once. The hypothesis that each member is an algebraic space is unused by the diagonal
clause, and is retained in it because it is a hypothesis of the source.

Every implicit argument of
`AlgebraicGeometry.Space.isRepresentable_of_locally_covering_of_le_power` is supplied explicitly
at each use site, as in `AlgebraicGeometry.Space.relativelyRepresentable_of_isFinite`: leaving
them to be inferred spends more than the default heartbeat budget on a single `isDefEq`.

## References

* [Stacks Project, Tag 02WR](https://stacks.math.columbia.edu/tag/02WR)
* [Stacks Project, Tag 025Y](https://stacks.math.columbia.edu/tag/025Y)
* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
* [Stacks Project, Tag 05VM](https://stacks.math.columbia.edu/tag/05VM)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Local surjectivity of an atlas -/

/-- **An atlas is locally surjective.** A relatively representable morphism from a representable
presheaf whose represented base changes are surjective and étale is locally surjective for the
fppf topology: étale morphisms are flat and locally of finite presentation, so Stacks 05VM
applies. Both properties are applied to the same base-change square, so no two choices of
represented pullback have to be compared. -/
theorem isLocallySurjective_of_presheaf_surjective_etale
    {G : Sheaf (BigFppfOver.topology B S hS) (Type u)} {V : BigFppfOver B S hS}
    {a : yoneda.obj V ⟶ G.obj}
    (hsurjA : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) a)
    (hetA : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) a) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) a := by
  let _ : (BigFppfOver.topology B S hS).Subcanonical := BigFppfOver.subcanonical B S hS
  have hprop : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      ((fun _ _ f => _root_.AlgebraicGeometry.Flat f ∧
          _root_.AlgebraicGeometry.LocallyOfFinitePresentation f ∧
          _root_.AlgebraicGeometry.Surjective f) : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) a := by
    refine ⟨hetA.rep, fun A A' ζ fst snd sq => ?_⟩
    have h1 : _root_.AlgebraicGeometry.Etale
      ((BigFppfOver.toScheme B S hS).map snd) := hetA.property ζ fst snd sq
    obtain ⟨hflat, -, hlfp⟩ :=
      _root_.AlgebraicGeometry.Etale.iff_flat_and_formallyUnramified.1 h1
    exact ⟨hflat, hlfp, hsurjA.property ζ fst snd sq⟩
  exact isLocallySurjective_of_representable_flat_locallyOfFinitePresentation_surjective
    B S hS (⟨a⟩ : (BigFppfOver.topology B S hS).yoneda.obj V ⟶ G) hprop

end AlgebraicGeometry.Space

end
