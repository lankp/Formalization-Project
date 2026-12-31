/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedZariskiModuleBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompCoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSpaceMapComp
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Descent.AssociatedModule.NatIsoSquare
public import Preliminaries.SitesAndSheaves.Descent.SingletonCoalgebraObj
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffective

/-!
# The Zariski module of a quasi-coherent module on a scheme

## Main definitions

* `AlgebraicGeometry.Space.representedZariskiModuleQuasicoherentSchemeIso`: a quasi-coherent module
  on a scheme `U` is recovered from the associated module on the small étale site of the algebraic
  space `U`.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- Let `M` be a quasi-coherent module on the scheme `U`. The restriction to the Zariski site of
the associated module on the small étale site of the algebraic space `U` is isomorphic to `M`. -/
def representedZariskiModuleQuasicoherentSchemeIso
    (M : (SheafOfModules.isQuasicoherent
      ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf).FullSubcategory) :
    representedZariskiModule B S hS U
        ((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj M).obj ≅ M.obj :=
  haveI := _root_.AlgebraicGeometry.SmallEtale.unitIsoOnQuasicoherent (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property M
  (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).mapIso
      ((representedSmallEtaleModuleEquivalence B S hS U).unitIso.app
        ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleEquivalence'
          (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U)
          U.left.property).functor.obj M).obj).symm ≪≫
    (asIso ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U)
      U.left.property).unit.app M.obj)).symm

end AlgebraicGeometry.Space

end
