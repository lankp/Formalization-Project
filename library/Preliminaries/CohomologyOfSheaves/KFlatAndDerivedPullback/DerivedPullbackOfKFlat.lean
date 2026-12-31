/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DerivedStalk/DerivedPullback.lean,
StacksFrontier/AlgebraicGeometry/GenericFlatness/FlatSingleDerivedPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional

/-!
# The derived pullback of a K-flat complex

For a morphism $f$ of ringed spaces and a K-flat complex $K$, the derived pullback $Lf^*K$ is the
complex $f^*K$.  So $Lf^*(\mathcal F[0]) \cong (f^*\mathcal F)[0]$ for a flat module $\mathcal F$.

## Main definitions

* `DCAG.Cohomology.derivedPullbackIsoPullbackOfKFlat`: $Lf^*K \cong f^*K$ in the derived category.
* `DCAG.Cohomology.derivedPullbackSingleIso`: $Lf^*(\mathcal F[0]) \cong (f^*\mathcal F)[0]$ for a
  flat module $\mathcal F$.

## References

* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open RingedSpaceModuleAdjunction

namespace DCAG.Cohomology

universe w₁ w₂ u

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (K : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ)

/-- For a K-flat complex $K$, the derived pullback $Lf^*K$ is $f^*K$. -/
def derivedPullbackIsoPullbackOfKFlat
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y))]
    (hK : KFlatDerivedPullback.KFlatComplex Y K) :
    (DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj
        (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj
        (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  haveI := KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat
    f K hK
  (DerivedAdjunctionOnRingedSpaces.derivedPullback f).mapIso
      ((DerivedCategory.quotientCompQhIso
        (SheafOfModules.{u} (structureSheafRing Y))).app K).symm ≪≫
    asIso ((DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f).app
      ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
        (ComplexShape.up ℤ)).obj K)) ≪≫
    DerivedCategory.Qh.mapIso (((modulePullback f).mapHomotopyCategoryFactors
      (ComplexShape.up ℤ)).app K) ≪≫
    (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (structureSheafRing X))).app _

attribute [local instance] HasDerivedCategory.standard

/-- For a flat $\mathcal O_Y$-module $\mathcal F$, $Lf^*(\mathcal F[0]) \cong (f^*\mathcal F)[0]$.
-/
def derivedPullbackSingleIso (F : SheafOfModules.{u} (structureSheafRing Y))
    (hF : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := Y.sheaf) F) :
    (DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) 0).obj F) ≅
      (DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing X)) 0).obj
        ((modulePullback f).obj F) :=
  haveI : IsIso ((DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f).app
      ((HomotopyCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) 0).obj F)) :=
    KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat f _
      (DCAG.SheafOfModules.KFlatResolution.kFlat_single_of_isFlat Y.sheaf F hF 0)
  (DerivedAdjunctionOnRingedSpaces.derivedPullback f).mapIso
      ((DerivedCategory.singleFunctorIsoCompQh _ 0).app F) ≪≫
    asIso ((DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f).app _) ≪≫
    DerivedCategory.Qh.mapIso (((modulePullback f).mapHomotopyCategoryFactors
      (ComplexShape.up ℤ)).app _) ≪≫
    (DerivedCategory.quotientCompQhIso _).app _ ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (modulePullback f) (ComplexShape.up ℤ) 0).app F) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app ((modulePullback f).obj F)).symm

end DCAG.Cohomology

end
