/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/AffineHomToStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffinePerfectSections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CoherentTorAmplitudePerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullbackPerfect
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackId
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackSingleUnit
public import Preliminaries.MoreOnAlgebra.Perfect.Characterizing
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsRingIso

/-!
# Morphisms from a perfect object of high Tor amplitude to the structure sheaf

Let `Y` be an affine algebraic space and `P` a perfect object of `D(𝒪_Y)` with Tor amplitude in
`[a, b]`. Then every morphism `P ⟶ 𝒪_Y[-n]` vanishes for `n < a`. Over `Y = Spec A` the object
`P` is represented by a complex of finite projective `A`-modules sitting in degrees `[a, b]`
(Stacks 0658), which has no term in degree `n`.

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackIdentityIso`: `L(𝟙_X)^* ≅ 𝟭`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck modules_abelian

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
    DCAG.DerivedRingIso.mapDerivedCategoryIdIso

end AlgebraicGeometry.Space

end
