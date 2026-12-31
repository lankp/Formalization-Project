/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenImmersionModuleEssentialImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DimensionFunction
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModuleEssentialImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProperTFAE
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallToposPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricDerivedStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleStalk
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.Length.Finiteness
public import Preliminaries.CommutativeAlgebra.Localization.LocalizedModuleTwoStep
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Integral
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialSurjectivity
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAdditive
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkColimits
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Dualizing.ExtRegularElement
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTor
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# The counit of modules along an open immersion

Let `j : U ⟶ X` be an open immersion of algebraic spaces over a scheme `S`. The direct image `j_*`
of `𝒪`-modules is fully faithful
(`AlgebraicGeometry.Space.fullyFaithfulModulePushforwardOfIsOpenImmersion`), so the counit
`j^*j_*F ⟶ F` of the adjunction of pullback and direct image is an isomorphism.

## Main results

* `AlgebraicGeometry.Space.isIso_modulePullbackAdjunction_counit_of_isOpenImmersion`: the counit
  `j^*j_*F ⟶ F` is invertible.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {U X : AlgebraicSpaces B S hS}

/-- The counit along an open immersion is invertible. For an open immersion `j : U ⟶ X` of algebraic
spaces and every `𝒪_U`-module `F`, the counit `j^*j_*F ⟶ F` of the adjunction of pullback and direct
image is an isomorphism: the right adjoint `j_*` is fully faithful. -/
theorem isIso_modulePullbackAdjunction_counit_of_isOpenImmersion (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom) (F : Modules.{u, u} B S hS U.1 U.2) :
    IsIso ((modulePullbackAdjunction B S hS j).counit.app F) :=
  have := (fullyFaithfulModulePushforwardOfIsOpenImmersion B S hS j hj).full
  have := (fullyFaithfulModulePushforwardOfIsOpenImmersion B S hS j hj).faithful
  inferInstance

end AlgebraicGeometry.Space
