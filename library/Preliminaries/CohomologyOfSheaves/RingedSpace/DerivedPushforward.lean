/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RingedSpace/DerivedPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleShift
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace

/-!
# The derived direct image of modules on ringed spaces

For a morphism $f : X \to Y$ of ringed spaces the derived direct image
$Rf_* : D(\mathcal{O}_X) \to D(\mathcal{O}_Y)$ is the right derived functor of the direct image, for
arbitrary models of the derived categories.

## Main definitions

* `AlgebraicGeometry.RingedSpace.derivedPushforward`: the functor $Rf_*$.
* `AlgebraicGeometry.RingedSpace.derivedPushforwardUnit`: the map $f_*K \to Rf_*K$.

## Main results

* `AlgebraicGeometry.RingedSpace.isIso_derivedPushforwardUnit_app_of_isKInjective`: the map
  $f_*I \to Rf_*I$ is an isomorphism for a K-injective complex $I$.
-/

@[expose] public noncomputable section

open CategoryTheory RingedSpaceModuleAdjunction

namespace AlgebraicGeometry.RingedSpace

universe u w

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The functor from the homotopy category of complexes of $\mathcal{O}_X$-modules to
$D(\mathcal{O}_Y)$ that takes the direct image in each degree. -/
def pushforwardToDerivedCategory
    [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing Y))] :
    HomotopyCategory (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) :=
  (modulePushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- The direct image of complexes has a right derived functor. -/
instance pushforwardToDerivedCategory_hasRightDerivedFunctor
    [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing Y))] :
    (pushforwardToDerivedCategory f).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X))
        (ComplexShape.up ℤ)) := by
  have := (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
    u, w, u, u + 1, u + 1, u + 1} (pushforwardToDerivedCategory f)
    (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _)).1
  infer_instance

/-- The derived direct image $Rf_* : D(\mathcal{O}_X) \to D(\mathcal{O}_Y)$. -/
def derivedPushforward
    [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing Y))] :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) :=
  (pushforwardToDerivedCategory f).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))

/-- The map $f_*K \to Rf_*K$, natural in the complex $K$. -/
def derivedPushforwardUnit
    [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing Y))] :
    pushforwardToDerivedCategory f ⟶ DerivedCategory.Qh ⋙ derivedPushforward f :=
  (pushforwardToDerivedCategory f).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))

/-- The functor $Rf_*$ is a right derived functor of the direct image of complexes. -/
instance derivedPushforward_isRightDerivedFunctor
    [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing Y))] :
    (derivedPushforward f).IsRightDerivedFunctor (derivedPushforwardUnit f)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)) :=
  inferInstanceAs
    (((pushforwardToDerivedCategory f).totalRightDerived DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X))
          (ComplexShape.up ℤ))).IsRightDerivedFunctor
      ((pushforwardToDerivedCategory f).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X))
          (ComplexShape.up ℤ))) _)

/-- For a K-injective complex $I$ the map $f_*I \to Rf_*I$ is an isomorphism. -/
theorem isIso_derivedPushforwardUnit_app_of_isKInjective
    [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing Y))]
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) (hI : I.IsKInjective) :
    IsIso ((derivedPushforwardUnit f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    (pushforwardToDerivedCategory f)
    (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _)).2
    DerivedCategory.Qh _ (derivedPushforwardUnit f) I hI

end AlgebraicGeometry.RingedSpace

end
