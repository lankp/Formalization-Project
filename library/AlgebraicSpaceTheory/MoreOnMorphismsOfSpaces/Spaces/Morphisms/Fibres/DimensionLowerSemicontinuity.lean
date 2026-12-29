/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Fibres/DimensionLowerSemicontinuity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Semicontinuity.Basic
public import SchemeTheory.MoreOnMorphisms.FibrewiseDenseRelativeDimension
public import SchemeTheory.MoreOnMorphisms.Morphisms.FibreDimension.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import SchemeTheory.Varieties.GeometricFieldChange.QuasiFiniteCodimensionOne
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.ConnectedNeighborhoods
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Morphisms.Fibres.DimensionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented

/-!
# Lower semicontinuity of the fibre dimension of a flat morphism

The fibre-dimension function of a flat morphism of algebraic spaces over a scheme `S` of finite
presentation is lower semicontinuous on the points of its target.

## Main results

* `AlgebraicGeometry.Space.fiberDimension_yoneda_map_class`: for a morphism of the big fppf site
  the fibre-dimension function of the represented morphism of algebraic spaces is the
  fibre-dimension function of the underlying morphism of schemes.

## Implementation notes

The statement is reduced to the corresponding statement for schemes, Stacks 0D4H, in two steps.

First, for a morphism `h` of the big fppf site over `S` whose represented morphism of algebraic
spaces is of finite type, the fibre dimension of `yoneda.map h` at a field-valued point is the
dimension of the fibre of the morphism of schemes over the corresponding scheme point: by Stacks
0D4M the former is the dimension of a fibre product, which is represented by a fibre product in
the site, whose underlying scheme is the scheme-theoretic fibre because the base is a one-point
affine scheme. Points of a represented presheaf are homeomorphic to points of the representing
scheme (Stacks 03BX), so lower semicontinuity transports.

Second, the general case is local on the target in two stages. An étale atlas of the target is
surjective and open on points, and lower semicontinuity descends along a surjective open map; so
it suffices to treat the base change along the atlas, which by Stacks 0D4N has the same
fibre-dimension function read through the map on points. The atlas is represented, so its points
are those of a scheme, and the question becomes local on that scheme; on an affine open the base
change has an affine surjective étale cover (Stacks 03H6) whose induced morphism of schemes is
flat and of finite presentation, which is the case already treated.

## References

* [Stacks Project, Tag 0D4P](https://stacks.math.columbia.edu/tag/0D4P)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Pullbacks of presheaves on the big fppf site exist; stated directly since instance search
through the functor category times out. -/
local instance (priority := high) hasLimit_cospan_presheaf_DimensionLowerSemicontinuity
    {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ H) (g : G ⟶ H) :
    HasLimit (cospan f g) :=
  @HasLimitsOfShape.has_limit _ _ _ _ functorCategoryHasLimitsOfShape _

/-- For a morphism `h` of the big fppf site over `S` whose represented morphism of algebraic
spaces is of finite type, the fibre dimension at a field-valued point of the target is the
dimension of the scheme-theoretic fibre of the underlying morphism of schemes over the
corresponding point.

By Stacks 0D4M the left-hand side is the dimension of the fibre product of `yoneda.map h` with
the morphism the point represents. That fibre product is represented, by a fibre product taken in
the site, and the scheme representing it is the scheme-theoretic fibre: the base of the second
projection is the one-point scheme `Spec k`. -/
theorem fiberDimension_yoneda_map_class {U V : BigFppfOver B S hS} (h : U ⟶ V)
    (hft : IsFiniteType B S hS (yoneda.map h))
    (p : FieldValuedPoint B S hS (yoneda.obj V)) :
    fiberDimension B S hS (yoneda.map h) (p.class B S hS (yoneda.obj V)) =
      ((BigFppfOver.toScheme B S hS).map h).fiberDimension (schemePoint B S hS V p) := by
  classical
  have hlft : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map h) :=
    (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget h).mp hft.1
  have hvalue : (yonedaEquiv.symm p.value :
      yoneda.obj (p.siteObject B S hS (yoneda.obj V)) ⟶ yoneda.obj V) = yoneda.map p.value :=
    yonedaEquiv.symm_apply_eq.mpr (yonedaEquiv_yoneda_map p.value).symm
  have hsite : IsPullback (yoneda.map (pullback.fst p.value h))
      (yoneda.map (pullback.snd p.value h)) (yonedaEquiv.symm p.value) (yoneda.map h) := by
    rw [hvalue]
    exact Functor.map_isPullback yoneda (IsPullback.of_hasPullback p.value h)
  have hscheme : IsPullback
      ((BigFppfOver.toScheme B S hS).map (pullback.snd p.value h))
      ((BigFppfOver.toScheme B S hS).map (pullback.fst p.value h))
      ((BigFppfOver.toScheme B S hS).map h)
      ((BigFppfOver.toScheme B S hS).map p.value) :=
    (Functor.map_isPullback (BigFppfOver.toScheme B S hS)
      (IsPullback.of_hasPullback p.value h)).flip
  have hsub : Subsingleton ((BigFppfOver.toScheme B S hS).obj
      (p.siteObject B S hS (yoneda.obj V))) :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of p.carrier)))
  have hpre : ((BigFppfOver.toScheme B S hS).map (pullback.fst p.value h)) ⁻¹'
      {(IsLocalRing.closedPoint p.carrier :
        (BigFppfOver.toScheme B S hS).obj (p.siteObject B S hS (yoneda.obj V)))} = Set.univ :=
    Set.eq_univ_of_forall fun z ↦
      Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (@Subsingleton.elim _ hsub _ _))
  have hfibre : topologicalKrullDim
        (((BigFppfOver.toScheme B S hS).map (pullback.fst p.value h)).fiber
          (IsLocalRing.closedPoint p.carrier)) =
      topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj (pullback p.value h)) :=
    IsHomeomorph.topologicalKrullDim_eq _
      (Homeomorph.isHomeomorph
        ((((BigFppfOver.toScheme B S hS).map (pullback.fst p.value h)).fiberHomeo _).trans
          ((Homeomorph.setCongr hpre).trans
            (Homeomorph.Set.univ
              ((BigFppfOver.toScheme B S hS).obj (pullback p.value h))))))
  calc fiberDimension B S hS (yoneda.map h) (p.class B S hS (yoneda.obj V))
      = dimension B S hS (pullback (yonedaEquiv.symm p.value) (yoneda.map h))
        (isAlgebraicSpace_pullback B S hS (yonedaEquiv.symm p.value) (yoneda.map h)
          (isAlgebraicSpace_yoneda B S hS (p.siteObject B S hS (yoneda.obj V)))
          (isAlgebraicSpace_yoneda B S hS U) (isAlgebraicSpace_yoneda B S hS V)) :=
        (fiberDimension_eq_dimension_pullback B S hS (yoneda.map h)
          (isAlgebraicSpace_yoneda B S hS U) (isAlgebraicSpace_yoneda B S hS V) hft p).1
    _ = dimension B S hS (yoneda.obj (pullback p.value h))
          (isAlgebraicSpace_yoneda B S hS (pullback p.value h)) :=
        (dimension_eq_of_iso B S hS (isAlgebraicSpace_yoneda B S hS (pullback p.value h))
          (isAlgebraicSpace_pullback B S hS (yonedaEquiv.symm p.value) (yoneda.map h)
            (isAlgebraicSpace_yoneda B S hS (p.siteObject B S hS (yoneda.obj V)))
            (isAlgebraicSpace_yoneda B S hS U) (isAlgebraicSpace_yoneda B S hS V))
          (hsite.isoIsPullback _ _ (IsPullback.of_hasPullback _ _))).symm
    _ = topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj (pullback p.value h)) :=
        dimension_yoneda_eq_topologicalKrullDim B S hS (pullback p.value h)
    _ = ((BigFppfOver.toScheme B S hS).map (pullback.fst p.value h)).fiberDimension
          (IsLocalRing.closedPoint p.carrier) := hfibre.symm
    _ = ((BigFppfOver.toScheme B S hS).map h).fiberDimension (schemePoint B S hS V p) :=
        congrFun (Scheme.Hom.fiberDimension_eq_of_isPullback hscheme) _

end AlgebraicGeometry.Space

end
