/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleModulePullbackTensorSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleKFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.SmallEtaleDerivedPullbackCoherence
public import Preliminaries.ModulesOnSites.Sheaf.FlatCoverOfSize
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionFactsOfSize
public import Preliminaries.CohomologyOnSites.DerivedPullback.BoundedAbovePreservation
public import Preliminaries.CohomologyOnSites.DerivedPushforward.PullbackInvertsQuasiIsoOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPullback.CompositionOfToposHom
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackTriangulated
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModulesComparisonAdjunction

/-!
# The comparison of the two pullbacks of modules along a morphism of algebraic spaces

For a morphism `a : X' ⟶ X` of algebraic spaces, the pullback of modules of the morphism of
small étale ringed topoi, built from `toModulesHom`, and `AlgebraicGeometry.Space.modulePullback`,
built from `toRingedToposModulesHom`, are compared by
`AlgebraicGeometry.Space.pullbackModulesIsoModulePullback`, a uniqueness of left adjoints. This
file shows that this comparison is the `eqToIso` of the equation of the two four-field morphisms
of ringed topoi, so that it is transparent to every construction made from the pullback, such as
the comparison of Stacks 03EL.

## Main results

* `AlgebraicGeometry.Space.pullbackModulesIsoModulePullback_eq_eqToIso`.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X X' : AlgebraicSpaces B S hS}

/-- **The comparison of the two pullbacks of modules along a morphism of algebraic spaces is an
`eqToIso`**: it is the identification induced by
`AlgebraicGeometry.RingedToposHom.toModulesHom_eq_toRingedToposModulesHom`. -/
theorem pullbackModulesIsoModulePullback_eq_eqToIso (a : X' ⟶ X) :
    pullbackModulesIsoModulePullback B S hS a =
      eqToIso (congrArg (fun g : DCAG.Sheaves.RingedToposModules.RingedToposHom
          (smallEtaleRingedTopos B S hS X') (smallEtaleRingedTopos B S hS X) ↦
          DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
            (X := smallEtaleRingedTopos B S hS X') (Y := smallEtaleRingedTopos B S hS X) g)
        (RingedToposHom.toModulesHom_eq_toRingedToposModulesHom
          (smallEtaleRingedToposHom B S hS a))) := by
  simp only [pullbackModulesIsoModulePullback, modulePullbackAdjunction,
    pushforwardModulesIsoModulePushforward_eq_eqToIso, modulePushforwardIso_eq_eqToIso]
  exact DCAG.Sheaves.RingedToposModules.leftAdjointUniq_ofNatIsoRight_eq_eqToIso
    (RingedToposHom.toModulesHom_eq_toRingedToposModulesHom (smallEtaleRingedToposHom B S hS a))
    (smallEtaleRingedToposHom B S hS a).toModulesPushforwardIso
    (smallEtaleRingedToposHom B S hS a).pushforwardModulesIso
    (pushforwardModules_eq_modulePushforward B S hS a)
    (RingedToposHom.pushforwardModulesIso_hom_app_comp_eqToHom (smallEtaleRingedToposHom B S hS a))

end AlgebraicGeometry.Space

end
