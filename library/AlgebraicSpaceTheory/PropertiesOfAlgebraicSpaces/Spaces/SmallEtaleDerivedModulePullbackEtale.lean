/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedModulePullbackEtale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor

/-!
# The derived pullback along an étale morphism

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackIsoEtale`: for an étale morphism
  `a : X ⟶ Y`, the derived pullback `La^*` is the functor that the exact restriction of modules to
  `X` induces.
* `AlgebraicGeometry.Space.etaleDerivedModuleAdjunction`: this functor is left adjoint to `Ra_*`.

## References

* [Stacks Project, Tag 03LV](https://stacks.math.columbia.edu/tag/03LV)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- For an étale morphism `a : X ⟶ Y`, the isomorphism of `La^*` with the functor that the
restriction of modules to `X` induces on derived categories. -/
def smallEtaleDerivedModulePullbackIsoEtale (a : X ⟶ Y) (ha : IsEtale B S hS a.hom) :
    smallEtaleDerivedModulePullback B S hS a ≅
      (etaleModulePullback.{u, u} B S hS a ha).mapDerivedCategory :=
  let F := DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
    (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
    (smallEtaleRingedToposHom B S hS a).toModulesHom
  let G : type_of% F := etaleModulePullback.{u, u} B S hS a ha
  haveI : G.Additive := etaleModulePullback_additive B S hS a ha
  haveI : PreservesFiniteLimits G := preservesFiniteLimits_etaleModulePullback B S hS a ha
  haveI : PreservesFiniteColimits G := preservesFiniteColimits_etaleModulePullback B S hS a ha
  DCAG.Homology.leftDerivedIsoMapDerivedCategoryOfIso F G
    (smallEtaleDerivedModulePullback B S hS a)
    (smallEtaleDerivedModulePullbackComparison B S hS a)
    (pullbackModulesIsoModulePullback B S hS a ≪≫ modulePullbackIsoEtaleModulePullback B S hS a ha)

/-- For an étale morphism `a : X ⟶ Y`, the functor that the restriction to `X` induces on derived
categories is left adjoint to `Ra_*`. -/
def etaleDerivedModuleAdjunction (a : X ⟶ Y) (ha : IsEtale B S hS a.hom) :
    (etaleModulePullback.{u, u} B S hS a ha).mapDerivedCategory ⊣
      derivedPushforward (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS a) :=
  (smallEtaleDerivedModuleAdjunction B S hS a).ofNatIsoLeft
    (smallEtaleDerivedModulePullbackIsoEtale B S hS a ha)

end AlgebraicGeometry.Space
