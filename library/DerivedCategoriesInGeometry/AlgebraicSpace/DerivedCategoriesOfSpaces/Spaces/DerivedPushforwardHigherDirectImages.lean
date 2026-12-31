/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedPushforwardHigherDirectImages.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedBaseChange
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Preliminaries.CohomologyOnSites.Sites.GlobalSections.ModuleCohomologyComparison
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.Exactness
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.SingleObject
public import Preliminaries.ModulesOnSites.Sites.Topos.AbelianPushforwardExact

/-!
# The derived direct image and the higher direct images

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S`.  The derived direct image `Rf_*
: D(𝒪_X) ⥤ D(𝒪_Y)` is exact, its cohomology on a module is given by the higher direct images, and
`R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*`.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedModulePushforwardIso`: `Rf_*` as the right derived
  functor of `AlgebraicGeometry.Space.modulePushforward`
* `AlgebraicGeometry.Space.homologyDerivedModulePushforwardSingleIso`: `H^m(Rf_*(𝓕[-a])) ≅
  R^{m-a}f_*𝓕`
* `AlgebraicGeometry.Space.smallEtaleDerivedPushforwardCompIso`,
  `AlgebraicGeometry.Space.derivedModulePushforwardCompIso`: `R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*`
* `AlgebraicGeometry.Space.isTriangulated_derivedModulePushforward`: `Rf_*` is exact

## References

* [Stacks Project, Tag 07A5](https://stacks.math.columbia.edu/tag/07A5)
* [Stacks Project, Tag 0D6E](https://stacks.math.columbia.edu/tag/0D6E)
* [Stacks Project, Tag 015A](https://stacks.math.columbia.edu/tag/015A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives

attribute [local instance] isGrothendieckAbelian_modules


attribute [local instance]
  DCAG.Cohomology.DerivedPullbackOfToposHom.hasLeftDerivedFunctor_pullbackOnHomotopy

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y Z : AlgebraicSpaces B S hS}

/-- The derived direct image along the morphism of small étale ringed topoi of `f` is the right
derived functor of the direct image of modules. -/
def smallEtaleDerivedModulePushforwardIso (f : X ⟶ Y) :
    smallEtaleDerivedModulePushforward B S hS f ≅
      (DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f) :
        DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
          DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)) :=
  @DCAG.DerivedFunctor.totalRightDerivedIsoOfIso _ _ _
    (isGrothendieckAbelian_modules B S hS X.1 X.2) _ _ _ _ _
    (smallEtaleRingedToposHom B S hS f).pushforwardModules
    (Functor.additive_of_iso (F := modulePushforward B S hS f)
      (pushforwardModulesIsoModulePushforward B S hS f).symm) (modulePushforward B S hS f)
    (modulePushforward_additive B S hS f) (pushforwardModulesIsoModulePushforward B S hS f)

/-- For an `𝒪_X`-module `𝓕` and `m - a = n`, `H^m(Rf_*(𝓕[-a])) ≅ R^n f_*𝓕`. -/
def homologyDerivedModulePushforwardSingleIso (f : X ⟶ Y)
    (M : Modules.{u, u} B S hS X.1 X.2) (a m : ℤ) (n : ℕ) (hn : m - a = n) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) m).obj
        ((DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).obj
          ((DerivedCategory.singleFunctor (Modules.{u, u} B S hS X.1 X.2) a).obj M)) ≅
      ((modulePushforward B S hS f).rightDerived n).obj M :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  DCAG.DerivedFunctor.homologyTotalRightDerivedSingleShiftIso (modulePushforward B S hS f)
    (DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f))
    ((DCAG.DerivedFunctor.homotopyMap (modulePushforward B S hS f)).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
    (exists_quasiIso_isKInjective_modules B S hS X.1 X.2) M a m n hn

/-- The functor `Rf_*` commutes with shifts. -/
instance commShift_derivedModulePushforward (f : X ⟶ Y) :
    (DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f) :
      DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
        DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift _
    ((DCAG.DerivedFunctor.homotopyMap (modulePushforward B S hS f)).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) ℤ

/-- The functor `Rf_*` preserves distinguished triangles. -/
instance isTriangulated_derivedModulePushforward (f : X ⟶ Y) :
    (DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f) :
      DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
        DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)).IsTriangulated :=
  DCAG.DerivedFunctor.isTriangulated_of_isRightDerivedFunctor
    (exists_quasiIso_isKInjective_modules B S hS X.1 X.2) _ _
    ((DCAG.DerivedFunctor.homotopyMap (modulePushforward B S hS f)).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))

/-- The isomorphism `Rf_* ⋙ Rg_* ≅ R(f ≫ g)_*` of derived direct images along the morphisms of small
étale ringed topoi. -/
def smallEtaleDerivedPushforwardCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallEtaleDerivedModulePushforward B S hS f ⋙ smallEtaleDerivedModulePushforward B S hS g ≅
      smallEtaleDerivedModulePushforward B S hS (f ≫ g) :=
  ((smallEtaleDerivedAdjunction B S hS g).comp
      (smallEtaleDerivedAdjunction B S hS f)).rightAdjointUniq
    ((smallEtaleDerivedAdjunction B S hS (f ≫ g)).ofNatIsoLeft
      (smallEtaleDerivedPullbackCompIso B S hS f g).symm)

/-- The isomorphism `R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*` of right derived functors of direct images of
modules. -/
def derivedModulePushforwardCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    (DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS (f ≫ g)) :
      DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
        DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)) ≅
      (DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f) :
        DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
          DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)) ⋙
        (DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS g) :
          DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2) ⥤
            DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)) :=
  (smallEtaleDerivedModulePushforwardIso B S hS (f ≫ g)).symm ≪≫
    (smallEtaleDerivedPushforwardCompIso B S hS f g).symm ≪≫
    Functor.isoWhiskerRight (smallEtaleDerivedModulePushforwardIso B S hS f) _ ≪≫
    Functor.isoWhiskerLeft _ (smallEtaleDerivedModulePushforwardIso B S hS g)

end AlgebraicGeometry.Space
