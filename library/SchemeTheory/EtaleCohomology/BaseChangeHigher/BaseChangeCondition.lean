/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/BaseChangeHigher/BaseChangeCondition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.ModulesOnSites.Sites.Cocontinuous.LowerShriekExactness
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.EtaleCohomology.Comparison.DerivedFunctor
public import SchemeTheory.EtaleCohomology.Descent.LimitPresentation
public import SchemeTheory.EtaleCohomology.Descent.PropertyB
public import SchemeTheory.MoreOnMorphisms.EtaleLocalizationQuasiFinite.PurelyInseparableDecomposition
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.TopologiesOnSchemes.Vtopology.CoveringExistence
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# The right derived functor of an exact functor

## Main definitions

* `DCAG.DerivedFunctor.exactMapDerivedCategoryPlusIso`: the right derived functor of an exact
  functor `F` is `F` in each degree.
* `DCAG.DerivedFunctor.exactRightDerivedPlusHomologyIso`: it commutes with homology.
* `DCAG.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso`: it commutes with the functors `X ↦
  X[-n]`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace DCAG.DerivedFunctor

section Exact

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The right derived functor of an exact functor `F` is `F` in each degree. -/
def exactMapDerivedCategoryPlusIso :
    F.mapDerivedCategoryPlus ≅ F.rightDerivedFunctorPlus :=
  letI : IsIso F.rightDerivedFunctorPlusUnith :=
    F.isIso_rightDerivedFunctorPlusUnit_of_preservesHomology
  Localization.liftNatIso DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)
    (DerivedCategory.Plus.Qh ⋙ F.mapDerivedCategoryPlus)
    (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus)
    F.mapDerivedCategoryPlus F.rightDerivedFunctorPlus
    (F.mapDerivedCategoryPlusFactorsh ≪≫ asIso F.rightDerivedFunctorPlusUnith)

/-- For an exact functor `F`, `Hⁿ(RF(K)) ≅ F(Hⁿ(K))`. -/
def exactRightDerivedPlusHomologyIso (n : ℤ) :
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      DerivedCategory.Plus.homologyFunctor C n ⋙ F :=
  Functor.isoWhiskerRight (exactMapDerivedCategoryPlusIso F).symm
      (DerivedCategory.Plus.homologyFunctor D n) ≪≫
    Functor.isoWhiskerLeft DerivedCategory.Plus.ι (derivedHomologyIso F n)

/-- For an exact functor `F`, `F(X[-n]) ≅ F(X)[-n]` in the bounded below derived category. -/
def exactMapDerivedCategoryPlusSingle (n : ℤ) :
    DerivedCategory.Plus.singleFunctor C n ⋙ F.mapDerivedCategoryPlus ≅
      F ⋙ DerivedCategory.Plus.singleFunctor D n :=
  (DerivedCategory.TStructure.t.plus.fullyFaithfulι.whiskeringRight _).preimageIso
    (F.mapDerivedCategorySingleFunctor n)

/-- For an exact functor `F`, `F(X)[-n] ≅ RF(X[-n])`. -/
def exactSingleFunctorRightDerivedPlusIso (n : ℤ) :
    F ⋙ DerivedCategory.Plus.singleFunctor D n ≅
      DerivedCategory.Plus.singleFunctor C n ⋙ F.rightDerivedFunctorPlus :=
  (exactMapDerivedCategoryPlusSingle F n).symm ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor C n)
      (exactMapDerivedCategoryPlusIso F)

end Exact

end DCAG.DerivedFunctor

namespace DCAG.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

/-- Étale sheaves of abelian groups on a scheme have enough injectives. -/
instance smallEtaleAbSheaf_enoughInjectives (X : Scheme.{u}) :
    EnoughInjectives (Sheaf (smallEtaleTopology X) Ab.{u + 1}) := by
  let : EssentiallySmall.{u + 1} X.Etale := inferInstance
  let : IsGrothendieckAbelian.{u + 1} (Sheaf (smallEtaleTopology X) Ab.{u + 1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u + 1} (smallEtaleTopology X) Ab.{u + 1}
  exact IsGrothendieckAbelian.enoughInjectives

end DCAG.EtaleCohomology
