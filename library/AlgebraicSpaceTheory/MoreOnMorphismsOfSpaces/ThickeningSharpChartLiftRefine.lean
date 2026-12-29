/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/ThickeningSharpChartLiftRefine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Algebra.Category.Ring.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdditivityOfDirectAndInverseImage
public import Preliminaries.ModulesOnSites.Sheaf.KernelIdealSheaf
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.RingTransport
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.ModuleTransport
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageAdjunction
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialImage
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjointPullPush
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleTopos
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedSubspaceIdeals
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Thickenings
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentials
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackHomAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackFree
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.LiftDifferenceDescent
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import Mathlib.CategoryTheory.Adjunction.Comma
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.ToposThickening.RestrictScalarsEssentialImage
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.Basic
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposLowerShriekUnit
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Coequalizers
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Preliminaries.SitesAndSheaves.Density
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.LeftExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleSectionsInjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallEtaleKernelQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardAssoc
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageChartProjectionExt
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageChartProjectionRing
public import Mathlib.Algebra.Module.Torsion.Basic
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentExistence
public import SchemeTheory.Schemes.Smooth.TildeTransport
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport

/-!
# The morphism of charts attached to a comorphism through a thickening is compatible with
refinement

Let `Z ⊆ X` be a thickening of algebraic spaces over a scheme `S` with inclusion `i : Z ⟶ X`,
let `c : X ⟶ W`, and let `a : 𝒪_W ⟶ (i ≫ c)_*(i^{-1}𝒪_X)` be a morphism of sheaves of rings.
`StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/ThickeningSharpChartSchemeHom.lean` attaches
to `a`, an **affine** étale scheme chart `V` of `W` and an étale scheme chart `j` of `X` above
`X ×_W V` a morphism of schemes `V' ⟶ V`, where `V'` is the chart of `X` carried by `j`.

That assignment is a *single* morphism `a` read on a chart diagram, and this file proves that it
is **functorial in the diagram**: in the chart of `X` (an étale chart above the one `j` carries
gives the restriction of the morphism) and in the chart of `W` (a chart of `W` above `V`,
with the index base changed to it, gives the morphism followed by the chart morphism).

Both are naturality statements about the chart projections of a direct image, which are the
projections of a limit over the charts: `AlgebraicGeometry.Space.ranChartCone_π_comp` is the
cone condition and `AlgebraicGeometry.Space.ranChartCone_π_map` the compatibility with a
morphism of charts of `W`, and both hold at an arbitrary sheaf of sets.

This is what makes the chartwise morphisms produced by `a` **agree on a common refinement**, and
so glue: two affine chart diagrams over `c` with a common chart of `X` above both give one and
the same section of `W` over that chart as soon as the two index chart morphisms are induced by
one morphism into a third chart of `W`.

## Main results

* `AlgebraicGeometry.Space.directImageChartProjection_index_comp`: the chart projections of a
  direct image form a cone over the indices, at an arbitrary sheaf of sets.

## Implementation notes

The index of the limit of chart sections is a `CategoryTheory.StructuredArrow`, and a morphism
`φ` of indices has for its `right` field a morphism of the charts of `X` *in the opposite
direction*; the two compatibilities are therefore stated with `φ.right` and with `m` for a
morphism `V₁ ⟶ V₂` of charts of `W`, and the base-changed index is the composite
`AlgebraicGeometry.Space.chartBaseChange` of `m` with the given index, which is the spelling
`AlgebraicGeometry.Space.chartBaseChangeMap_map` and
`AlgebraicGeometry.Space.chartProjection_map` use.

`AlgebraicGeometry.Space.thickeningLiftChartAppTop` is the value of `a` over the chart of `W`,
carried across the comparison of iterated direct images and projected to the chart of `X`, with
the unit of the thickening cancelled.  Each of those three factors is natural, the first two
being morphisms of sheaves and the third injective on the sections over a chart of a thickening
(`AlgebraicGeometry.Space.bijective_thickeningRingUnit_app`); so each compatibility is proved by
applying the unit and rewriting the three factors in turn.

The statements about morphisms of schemes are proved by `AlgebraicGeometry.ext_of_isAffine` from
the statements about maps of regular functions, the chart of `W` being affine; the statements
about morphisms of the site follow because the functor to schemes is faithful on the morphisms
over `S`.

**No `@[stacks]` attribute is placed.**  As in the files this one extends, what is proved is a
comparison internal to this development of two readings of [Stacks Project, Tag 03G8].

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8), the structure map.
* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3), diagrams of charts.
* [Stacks Project, Tag 05ZK](https://stacks.math.columbia.edu/tag/05ZK), thickenings.
* [Stacks Project, Tag 0CKE](https://stacks.math.columbia.edu/tag/0CKE), the tag this step is an
  input of.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-! ### The chart projections of a direct image, at an arbitrary sheaf -/

/-- The chart projection of a direct image is the cone projection of the comparison with its
right Kan extension form. -/
private theorem directImageChartProjection_app_eq_ranChartCone_π (f : X ⟶ Y)
    (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (a : (smallEtaleDirectImage B S hS f ⋙
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)).obj F) :
    (directImageChartProjection B S hS f V j).app F a =
      (ranChartCone B S hS X F.obj (chartBaseChange B S hS f V)).π.app j
        (((smallEtaleDirectImageRanIso B S hS f).hom.app F).hom.app (op V) a) :=
  (directImageChartProjection_app_apply B S hS f V j F a).trans
    (chartProjection_app_eq_ranChartCone_π B S hS f V j F _)

/-- **The chart projections of a direct image form a cone over the indices**: the projection to
a chart of `X` followed by restriction to a chart above it is the projection to the latter.

This is `AlgebraicGeometry.Space.chartProjection_naturality` for the direct image rather than
its right Kan extension form and at an arbitrary sheaf of sets, which is the generality the
chart reading of a comorphism through a thickening needs: the sheaf being projected there is the
iterated direct image `i_*(i^{-1}𝒪_X)`, not the structure sheaf. -/
theorem directImageChartProjection_index_comp (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    {j j' : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op}
    (φ : j ⟶ j') (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (a : (smallEtaleDirectImage B S hS f ⋙
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)).obj F) :
    F.obj.map φ.right ((directImageChartProjection B S hS f V j).app F a) =
      (directImageChartProjection B S hS f V j').app F a := by
  rw [directImageChartProjection_app_eq_ranChartCone_π,
    directImageChartProjection_app_eq_ranChartCone_π]
  exact ranChartCone_π_comp B S hS X F.obj (chartBaseChange B S hS f V) φ _

end AlgebraicGeometry.Space

end
