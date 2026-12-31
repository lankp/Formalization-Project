/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedModulePushforwardTotalRightDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedPushforwardBoundedBelow
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectImage

/-!
# The derived direct image as a total right derived functor

## Main results

* `AlgebraicGeometry.Space.totalRightDerived_modulePushforward_eq`: the total right derived functor
  of the direct image of modules is the derived direct image of the small étale ringed topoi.
-/

@[expose] public section

open CategoryTheory

universe u

/-- Equal functors have equal total right derived functors. -/
theorem CategoryTheory.Functor.totalRightDerived_eq_of_eq {C D H : Type*} [Category C]
    [Category D] [Category H] (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    {F G : C ⥤ H} (h : F = G) [hF : F.HasRightDerivedFunctor W]
    [hG : G.HasRightDerivedFunctor W] :
    F.totalRightDerived L W = G.totalRightDerived L W := by
  subst h
  rfl

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] isGrothendieckAbelian_modules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The total right derived functor of the direct image of modules is the derived direct image along
the morphism of small étale ringed topoi. -/
theorem totalRightDerived_modulePushforward_eq {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f) =
      derivedModulePushforward B S hS f :=
  Functor.totalRightDerived_eq_of_eq _ _ (mapHomotopyCategory_modulePushforward_comp_Qh_eq B S hS f)
    (hG := inferInstanceAs ((DCAG.Cohomology.DerivedPushforward.pushforwardOnHomotopy
      (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
      (smallEtaleRingedToposHom B S hS f)).HasRightDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
          (ComplexShape.up ℤ))))

end AlgebraicGeometry.Space

end
