/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/AffineHomToStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackEtale
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffinePerfectSections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CoherentTorAmplitudePerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackUnit
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleShift
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence

/-!
# The derived pullback along the identity

For an algebraic space `X` over a scheme `S`, the derived pullback along `𝟙_X` is the identity
functor of `D(𝒪_X)`.

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackIdentityIso`: `L(𝟙_X)^* ≅ 𝟭`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [-instance] modules_abelian

-- `SheafOfModules.hasBinBiprod`, universe-polymorphic in the module universe, gives a second
-- route to the biproducts of sheaves of modules, and the derived tensor product of the small étale
-- site no longer elaborates against it: the two routes leave the module universe stuck at
-- `max ?v ?w =?= u`.
attribute [-instance] SheafOfModules.hasBinBiprod

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat
  etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Derived pullback along an identity and along an isomorphism -/

/-- **The derived pullback along the identity is the identity**: `L(𝟙_X)^* ≅ 𝟭`. -/
def smallEtaleDerivedModulePullbackIdentityIso (X : AlgebraicSpaces B S hS) :
    smallEtaleDerivedModulePullback B S hS (𝟙 X) ≅
      𝟭 (DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :=
  let h : IsEtale B S hS (𝟙 X : X ⟶ X).hom := isEtale_of_isIso B S hS (𝟙 X : X ⟶ X).hom
  smallEtaleDerivedModulePullbackIsoEtale B S hS (𝟙 X) h ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
      (etaleModulePullbackIdIso B S hS h) ≪≫
    DCAG.Homology.mapDerivedCategoryIdIso

end AlgebraicGeometry.Space

end
