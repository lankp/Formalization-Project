/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/UnitComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOfSheaves.MayerVietorisAndLimits.BasisOfOpens
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.ModulesOnSites.Sheaf.FlatUnit
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.SheavesOfModules.TensorAndDuals.FlatPullback
public import Preliminaries.SitesAndSheaves.LocallyBijective

/-!
# The derived pullback of the structure sheaf

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The derived pullback of `O_Y`, placed
in degree zero, is `O_X`, since `O_Y` is flat.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackUnit.derivedPullbackUnitIso`: the isomorphism `Lf^* O_Y ≅ O_X`.

## Main results

* `DCAG.Cohomology.DerivedPullbackUnit.isFlat_unit`: the structure sheaf is flat.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory RingedSpaceModuleAdjunction TopologicalSpace
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

attribute [local instance] HasDerivedCategory.standard

universe u

namespace DCAG.Cohomology.DerivedPullbackUnit

section Unit

variable (Z : RingedSpace.{u, u})
  [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The structure sheaf of a ringed space is flat. -/
theorem isFlat_unit :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := Z.sheaf)
      (_root_.SheafOfModules.unit (structureSheafRing Z)) :=
  DCAG.SheafOfModules.isFlat_unit (RingedSpace.toRingedSite Z).O

end Unit

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The isomorphism `Lf^* O_Y ≅ f^* O_Y` in degree zero. It holds since `O_Y` is K-flat. It is
reducible since it only abbreviates this isomorphism. -/
abbrev derivedPullbackSingleUnitIso :
    (derivedPullback f).obj
        ((DerivedCategory.singleFunctor (_root_.SheafOfModules.{u} (structureSheafRing Y)) 0).obj
          (_root_.SheafOfModules.unit (structureSheafRing Y))) ≅
      (DerivedCategory.singleFunctor (_root_.SheafOfModules.{u} (structureSheafRing X)) 0).obj
        ((modulePullback f).obj (_root_.SheafOfModules.unit (structureSheafRing Y))) :=
  DCAG.Cohomology.derivedPullbackSingleIso f
    (_root_.SheafOfModules.unit (structureSheafRing Y)) (isFlat_unit Y)

/-- The isomorphism `Lf^* O_Y ≅ O_X`, for a morphism `f : X ⟶ Y` of ringed spaces. -/
def derivedPullbackUnitIso :
    (derivedPullback f).obj
        ((DerivedCategory.singleFunctor (_root_.SheafOfModules.{u} (structureSheafRing Y)) 0).obj
          (_root_.SheafOfModules.unit (structureSheafRing Y))) ≅
      (DerivedCategory.singleFunctor (_root_.SheafOfModules.{u} (structureSheafRing X)) 0).obj
        (_root_.SheafOfModules.unit (structureSheafRing X)) :=
  derivedPullbackSingleUnitIso f ≪≫
    (DerivedCategory.singleFunctor (_root_.SheafOfModules.{u} (structureSheafRing X)) 0).mapIso
      (modulePullbackObjUnitIso f)

end DCAG.Cohomology.DerivedPullbackUnit

end
