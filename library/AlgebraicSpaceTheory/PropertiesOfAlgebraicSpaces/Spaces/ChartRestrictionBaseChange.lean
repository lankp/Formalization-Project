/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartRestrictionBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.SiteConverse
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsCokernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartIdealSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.IdealZeroLocus
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentChartSectionsFinite
public import SchemeTheory.Varieties.Geometrically.Reduced
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionReadingsFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams

/-!
# Base change of the restriction of a quasi-coherent module to a chart

Let `a : X ⟶ Z` be a morphism of algebraic spaces over `S`, let `V` and `W` be étale charts of `Z`
and `X`, and let `g : W ⟶ V` be a morphism over `a`.  For a quasi-coherent `𝒪_Z`-module `G` the
inverse image along `g` of the restriction `G|_V` is the restriction `(a^* G)|_W`.  This is the
compatibility of Stacks 03M0 with Stacks 03LW.

## Main definitions

* `AlgebraicGeometry.Space.chartSmallEtaleRestrictionBaseChangeIso`: the isomorphism on the small
  étale sites of the charts.
* `AlgebraicGeometry.Space.restrictToChartBaseChangeIso`: the isomorphism on the schemes of the
  charts.

## References

* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Base change of the chart restriction -/

variable {X Z : AlgebraicSpaces B S hS}

/-- Let `g : W ⟶ V` be a morphism of charts over `a : X ⟶ Z`.  The inverse image along `g` of the
restriction of `G` to the small étale site of `V` is the restriction of `a^* G` to the small étale
site of `W`. -/
def chartSmallEtaleRestrictionBaseChangeIso (a : X ⟶ Z)
    (G : Modules.{u, u} B S hS Z.obj Z.property)
    (V : SmallEtale B S hS Z.obj) (W : SmallEtale B S hS X.obj)
    (g : W.obj.left ⟶ V.obj.left)
    (hg : yoneda.map g ≫ V.obj.hom = W.obj.hom ≫ a.hom) :
    (modulePullback B S hS (representedSpaceMap B S hS g)).obj
        (chartSmallEtaleRestriction B S hS Z G V) ≅
      chartSmallEtaleRestriction B S hS X ((modulePullback B S hS a).obj G) W :=
  (modulePullback B S hS (chartSpaceMapOver B S hS g)).mapIso
      (chartModuleRestrictionIsoChartSmallEtaleRestriction B S hS Z G V).symm ≪≫
    (chartModuleRestrictionBaseChangeIso B S hS a g hg).app G ≪≫
    chartModuleRestrictionIsoChartSmallEtaleRestriction B S hS X
      ((modulePullback B S hS a).obj G) W

/-- Let `g : W ⟶ V` be a morphism of charts over `a : X ⟶ Z` and let `G` be a quasi-coherent
`𝒪_Z`-module.  The inverse image along `g` of the module `G|_V` on the scheme of `V` is the module
`(a^* G)|_W` on the scheme of `W`.  The square of charts need not be cartesian. -/
def restrictToChartBaseChangeIso (a : X ⟶ Z)
    (G : Modules.{u, u} B S hS Z.obj Z.property) (hG : G.IsQuasicoherentOnSite)
    (V : SmallEtale B S hS Z.obj) (W : SmallEtale B S hS X.obj)
    (g : W.obj.left ⟶ V.obj.left)
    (hg : yoneda.map g ≫ V.obj.hom = W.obj.hom ≫ a.hom) :
    (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g)).obj
        (restrictToChart B S hS Z.property G V) ≅
      restrictToChart B S hS X.property ((modulePullback B S hS a).obj G) W :=
  (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g)).mapIso
      (restrictToChartIsoRestrictToChartScheme B S hS Z.property G V ≪≫
        restrictToChartSchemeIsoIdEtaleChart B S hS Z G hG V) ≪≫
    (restrictToChartSchemeBaseChangeIso g
      (chartSmallEtaleRestriction B S hS Z G V)
      (isQuasicoherentOnSite_chartSmallEtaleRestriction B S hS Z G hG V)).symm ≪≫
    (restrictToChartSchemeFunctor B S hS (yoneda.obj (chartFppfObject B S hS X W))
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS (chartFppfObject B S hS X W))
      (idEtaleChart B S hS (chartFppfObject B S hS X W))).mapIso
        (chartSmallEtaleRestrictionBaseChangeIso B S hS a G V W g hg) ≪≫
    (restrictToChartSchemeIsoIdEtaleChart B S hS X ((modulePullback B S hS a).obj G)
      (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS a G hG) W).symm ≪≫
    (restrictToChartIsoRestrictToChartScheme B S hS X.property
      ((modulePullback B S hS a).obj G) W).symm

end AlgebraicGeometry.Space

end
