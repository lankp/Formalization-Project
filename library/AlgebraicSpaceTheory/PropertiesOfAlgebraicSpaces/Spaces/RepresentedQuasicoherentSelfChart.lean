/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedQuasicoherentSelfChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartZariskiStalkOrdinary
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionReadingsFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorIsomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Restriction of modules on a representable algebraic space to the scheme

Let $U$ be a scheme. The restriction of a module on the algebraic space $h_U$ to the Zariski site of
$U$ is right adjoint to the functor of associated modules, and for a quasi-coherent module $M$ on
$U$ the restriction of the associated module is $M$.

## Main definitions

* `AlgebraicGeometry.Space.restrictToChartSelfChartIsoRestrictModule`: the restriction as the right
  adjoint.
* `AlgebraicGeometry.Space.representedZariskiRestrictionRepresentedQuasicoherentIso`: the
  restriction of the associated module.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- The restriction of a module $N$ on $h_U$ to the chart $U$ is the restriction to the Zariski site
of the module on the small étale site of $U$ which corresponds to $N$. -/
noncomputable def restrictToChartSelfChartIsoRestrictModule
    (N : Modules.{u, u} B S hS (yoneda.obj U)
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)) :
    restrictToChart B S hS (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U) N
        (selfChart B S hS U) ≅
      (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj
        ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj N) :=
  restrictToChartIsoRestrictToChartScheme B S hS
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U) N (selfChart B S hS U) ≪≫
    restrictToChartSchemeIdEtaleChartIso B S hS U N

/-- For a quasi-coherent module $M$ on $U$, the restriction to the chart $U$ of the associated
module on $h_U$ is $M$. -/
noncomputable def restrictToChartSelfChartRepresentedQuasicoherentIso
    (M : SheafOfModules.{u} ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf)
    (hM : SheafOfModules.IsQuasicoherent M) :
    restrictToChart B S hS (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)
        ((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj ⟨M, hM⟩).obj
        (selfChart B S hS U)
      ≅ M :=
  have := _root_.AlgebraicGeometry.SmallEtale.unitIsoOnQuasicoherent (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⟨M, hM⟩
  restrictToChartSelfChartIsoRestrictModule B S hS U _ ≪≫
    (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).mapIso
      ((representedSmallEtaleModuleEquivalence B S hS U).unitIso.app
        ((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj M)).symm ≪≫
    (asIso ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U)
      U.left.property).unit.app M)).symm

/-- For a quasi-coherent module $M$ on $U$, the restriction to the Zariski site of the associated
module on $h_U$ is $M$. -/
noncomputable def representedZariskiRestrictionRepresentedQuasicoherentIso
    (M : SheafOfModules.{u} ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf)
    (hM : SheafOfModules.IsQuasicoherent M) :
    representedZariskiRestriction B S hS U
        (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)
        ((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj ⟨M, hM⟩).obj
      ≅ M :=
  restrictToChartSelfChartRepresentedQuasicoherentIso B S hS U M hM

end AlgebraicGeometry.Space
