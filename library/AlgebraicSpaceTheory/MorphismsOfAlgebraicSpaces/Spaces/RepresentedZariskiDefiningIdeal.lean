/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedZariskiDefiningIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.Divisors.Immersion
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartPushSelfChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RepresentedChartZariskiIdeal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChange

/-!
# The defining ideal sheaf of a represented closed subspace

Let `j : R ⟶ V` be a morphism of a big fppf category whose underlying morphism of schemes is a
closed immersion.  The defining ideal sheaf of the closed subspace which `j` cuts out of `yoneda.obj
V` is a module on the small étale site of an algebraic space; the ideal sheaf of `j` is a module on
the small Zariski site of a scheme.  The first is the module associated to the second.

## Main definitions

* `AlgebraicGeometry.Space.representedAssociatedModuleIdealSheafIso`: this isomorphism.

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (V : BigFppfOver B S hS)
  {R : BigFppfOver B S hS} (j : R ⟶ V)

variable (hj : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j))

/-- **The defining ideal sheaf of a represented closed subspace** of `yoneda.obj V`, cut out by a
closed immersion `j : R ⟶ V`, is the module on the small étale site associated to the ideal sheaf of
the underlying closed immersion of schemes. -/
def representedAssociatedModuleIdealSheafIso :
    (representedSmallEtaleModuleEquivalence B S hS V).functor.obj
        ((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj V) V.left.property).obj
          (DCAG.ClosedImmersion.idealSheaf
            ((BigFppfOver.toScheme B S hS).map j).toLRSHom.toShHom)) ≅
      (definingIdealSheaf B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
        (closedSubspaceRange B S hS j hj)).toSheafOfModules :=
  (representedSmallEtaleModuleEquivalence B S hS V).functor.mapIso
      ((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj V) V.left.property).mapIso
        (chartZariskiIdealSheafSelfChartIsoIdealSheaf B S hS V j hj)).symm ≪≫
    representedAssociatedModuleChartZariskiIdealSheafIso B S hS V
      (definingIdealSheaf B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
        (closedSubspaceRange B S hS j hj))
      (isQuasicoherentOnSite_definingIdealSheaf B S hS
        ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
        (closedSubspaceRange B S hS j hj))

end AlgebraicGeometry.Space

end
