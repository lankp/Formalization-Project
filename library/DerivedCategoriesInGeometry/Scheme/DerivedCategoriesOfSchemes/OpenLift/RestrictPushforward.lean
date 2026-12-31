/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/OpenLift/RestrictPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.SpecFieldDerivedPullback
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Preliminaries.CohomologyOfSheaves.CechAndResolutions.KInjectiveRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.DerivedCategories.HomotopyCategory.AdjunctionComparison
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic

/-!
# The restriction of a derived direct image from an open

Let `j : U ⟶ X` be an open immersion of schemes.

## Main definitions

* `AlgebraicGeometry.openDerivedPushforwardRestrictionIso`: the isomorphism `Lj^*(Rj_* E) ≅ E`.

## Main results

* `AlgebraicGeometry.preservesFiniteLimits_modulePullback_of_isOpenImmersion`,
  `AlgebraicGeometry.preservesFiniteColimits_modulePullback_of_isOpenImmersion`: the pullback of
  modules along `j` is exact.

## References

* [Stacks, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPushforward
  derivedPushforwardUnit)

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-- The pullback of modules along an open immersion of schemes is left exact. -/
theorem preservesFiniteLimits_modulePullback_of_isOpenImmersion {U X : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] :
    PreservesFiniteLimits (modulePullback j.toLRSHom.toShHom) := by
  have h : PreservesFiniteLimits (Scheme.Modules.pullback j) :=
    preservesFiniteLimits_of_natIso (Scheme.Modules.restrictFunctorIsoPullback j)
  exact h

/-- The pullback of modules along an open immersion of schemes is right exact. -/
theorem preservesFiniteColimits_modulePullback_of_isOpenImmersion {U X : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] :
    PreservesFiniteColimits (modulePullback j.toLRSHom.toShHom) :=
  let : (modulePullback j.toLRSHom.toShHom).IsLeftAdjoint :=
    (modulePullbackPushforwardAdjunction j.toLRSHom.toShHom).isLeftAdjoint
  inferInstance

/-- For an additive functor `G` isomorphic to the identity, the identity of the derived category
extends the functor that `G` induces on the homotopy category. -/
def _root_.CategoryTheory.Functor.qhCompIdIso {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (G : C ⥤ C) [G.Additive] (e : G ≅ 𝟭 C) :
    DerivedCategory.Qh ⋙ 𝟭 (DerivedCategory C) ≅
      G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh :=
  Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight
    (DCAG.Homology.mapHomotopyCategoryIso e (ComplexShape.up ℤ) ≪≫
      Functor.mapHomotopyCategoryIdIso _ (ComplexShape.up ℤ)).symm DerivedCategory.Qh

/-- For an open immersion `j : U ⟶ X` and `E` in `D(𝒪_U)`, the isomorphism `Lj^*(Rj_* E) ≅ E`. -/
def openDerivedPushforwardRestrictionIso {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (E : DerivedCategory U.Modules) :
    (derivedPullback j.toLRSHom.toShHom).obj
      ((derivedPushforward j.toLRSHom.toShHom).obj E) ≅ E := by
  haveI := preservesFiniteLimits_modulePullback_of_isOpenImmersion j
  haveI := preservesFiniteColimits_modulePullback_of_isOpenImmersion j
  let Ur := U.toRingedSpace
  let jR : Ur ⟶ X.toRingedSpace := j.toLRSHom.toShHom
  let iR : Ur ⟶ Ur := 𝟙 Ur
  let P := modulePullback jR
  let Wi := HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Ur))
    (ComplexShape.up ℤ)
  let Wj := HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (ComplexShape.up ℤ)
  let RId := 𝟭 (DerivedCategory (SheafOfModules.{u} (structureSheafRing Ur)))
  let eFD := (modulePullback iR).qhCompIdIso
    ((Scheme.Modules.restrictFunctorIsoPullback (𝟙 U)).symm ≪≫ Scheme.Modules.restrictFunctorId)
  let eGD := (modulePushforward iR).qhCompIdIso (Scheme.Modules.pushforwardId U)
  have hbase : IsPullback iR iR jR jR :=
    IsPullback.of_horiz_isIso_mono ⟨by simp [iR]⟩
  let _ : RId.IsRightDerivedFunctor eFD.inv Wi :=
    Functor.isRightDerivedFunctor_of_inverts Wi RId eFD
  let _ : RId.IsRightDerivedFunctor eGD.inv Wi :=
    Functor.isRightDerivedFunctor_of_inverts Wi RId eGD
  let _ : P.mapDerivedCategory.IsRightDerivedFunctor P.mapDerivedCategoryFactorsh.inv Wj :=
    Functor.isRightDerivedFunctor_of_inverts Wj P.mapDerivedCategory P.mapDerivedCategoryFactorsh
  let eBC := DCAG.Cohomology.derivedPushforwardRestrictIso jR iR jR iR hbase
    (derivedPushforward jR) RId RId P.mapDerivedCategory
    (derivedPushforwardUnit jR) eGD.inv eFD.inv P.mapDerivedCategoryFactorsh.inv
  exact (SpecField.derivedPullbackMapDerivedIso jR).app
    ((derivedPushforward jR).obj E) ≪≫ eBC.app E

end AlgebraicGeometry
