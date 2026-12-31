/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulesSpellingBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposDerivedCategory
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectImage
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic

/-!
# Modules on an algebraic space and on its small étale topos

The sheaves of modules on the small étale site of an algebraic space `X` and those on its small
étale ringed topos are the same.

## Main definitions

* `AlgebraicGeometry.Space.spaceToToposModules`: the identity as a functor between the two.
* `AlgebraicGeometry.Space.singleSpaceToToposIso`: it commutes with modules placed in degree zero.
* `AlgebraicGeometry.Space.derivedPushforwardSpaceToToposIso`: it commutes with the derived direct
  image.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- The identity as a functor from the modules on the small étale site of `X` to those on its small
étale topos. -/
def spaceToToposModules (X : AlgebraicSpaces B S hS) :
    Modules.{u, u} B S hS X.1 X.2 ⥤ SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X) :=
  𝟭 _

/-- The functor `spaceToToposModules X` maps a module to itself. -/
@[simp]
theorem spaceToToposModules_obj (X : AlgebraicSpaces B S hS) (M : Modules.{u, u} B S hS X.1 X.2) :
    (spaceToToposModules X).obj M = M :=
  rfl

/-- The functor `spaceToToposModules X` maps a morphism to itself. -/
@[simp]
theorem spaceToToposModules_map (X : AlgebraicSpaces B S hS) {M M' : Modules.{u, u} B S hS X.1 X.2}
    (g : M ⟶ M') : (spaceToToposModules X).map g = g :=
  rfl

/-- The functor `spaceToToposModules X` commutes with modules placed in degree zero. -/
def singleSpaceToToposIso (X : AlgebraicSpaces B S hS) :
    spaceDerivedSingle B S hS X 0 ⋙ spaceToToposDerived X ≅
      spaceToToposModules X ⋙ DerivedCategory.singleFunctor
        (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) 0 :=
  Iso.refl _

/-- The functor `spaceToToposModules` commutes with the derived direct image. -/
def derivedPushforwardSpaceToToposIso (f : X ⟶ Y) :
    derivedModulePushforward B S hS f ⋙ spaceToToposDerived Y ≅
      spaceToToposDerived X ⋙ derivedPushforward (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f) :=
  Iso.refl _

/-- The components of `singleSpaceToToposIso X` are identities. -/
@[simp]
theorem singleSpaceToToposIso_hom_app (X : AlgebraicSpaces B S hS)
    (M : Modules.{u, u} B S hS X.1 X.2) :
    (singleSpaceToToposIso X).hom.app M = 𝟙 _ :=
  rfl

/-- The components of the inverse of `singleSpaceToToposIso X` are identities. -/
@[simp]
theorem singleSpaceToToposIso_inv_app (X : AlgebraicSpaces B S hS)
    (M : Modules.{u, u} B S hS X.1 X.2) :
    (singleSpaceToToposIso X).inv.app M = 𝟙 _ :=
  rfl

/-- The components of `derivedPushforwardSpaceToToposIso f` are identities. -/
@[simp]
theorem derivedPushforwardSpaceToToposIso_hom_app (f : X ⟶ Y) (K : spaceDerivedCategory B S hS X) :
    (derivedPushforwardSpaceToToposIso f).hom.app K = 𝟙 _ :=
  rfl

/-- The components of the inverse of `derivedPushforwardSpaceToToposIso f` are identities. -/
@[simp]
theorem derivedPushforwardSpaceToToposIso_inv_app (f : X ⟶ Y) (K : spaceDerivedCategory B S hS X) :
    (derivedPushforwardSpaceToToposIso f).inv.app K = 𝟙 _ :=
  rfl

end AlgebraicGeometry.Space
