/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/OpenImmersionSingleIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated

/-!
# The derived pullback along an open immersion on complexes and on modules

Let `i : X ⟶ Y` be an open immersion of ringed spaces. The derived pullback of a complex is its
degreewise pullback.

## Main definitions

* `DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackOpenImmersionComplexIso`: the isomorphism
  `Li^*(Q A) ≅ Q(i^* A)` for a complex `A`.
* `DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackOpenImmersionSingleIso`: the case of a module
  placed in one degree.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction ExtensionByZeroModules
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.HigherDirectImage

namespace DCAG.Cohomology.DerivedOpenImmersion

universe u

attribute [local instance] HasDerivedCategory.standard

section OpenImmersion

variable {X Y : RingedSpace.{u, u}} (i : X ⟶ Y) [SheafedSpace.IsOpenImmersion i]

/-- For an open immersion `i` of ringed spaces and a complex `A` of modules, the isomorphism
`Li^*(Q A) ≅ Q(i^* A)`. -/
def derivedPullbackOpenImmersionComplexIso
    (A : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ) :
    (derivedPullback i).obj (DerivedCategory.Q.obj A) ≅
      DerivedCategory.Q.obj
        (((modulePullback i).mapHomologicalComplex (ComplexShape.up ℤ)).obj A) :=
  (derivedPullbackOpenImmersionIso i).app _ ≪≫
    (modulePullback i).mapDerivedCategoryFactors.app A

/-- For an open immersion `i` of ringed spaces and a module `A` placed in degree `j`, the derived
pullback is `i^* A` placed in degree `j`. -/
def derivedPullbackOpenImmersionSingleIso (j : ℤ)
    (A : SheafOfModules.{u} (structureSheafRing Y)) :
    (derivedPullback i).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) j).obj A) ≅
      (DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing X)) j).obj
        ((modulePullback i).obj A) :=
  (derivedPullback i).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ
        (SheafOfModules.{u} (structureSheafRing Y)) j).app A) ≪≫
    derivedPullbackOpenImmersionComplexIso i _ ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (modulePullback i) (ComplexShape.up ℤ) j).app A) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ
      (SheafOfModules.{u} (structureSheafRing X)) j).app ((modulePullback i).obj A)).symm

end OpenImmersion

end DCAG.Cohomology.DerivedOpenImmersion

end
