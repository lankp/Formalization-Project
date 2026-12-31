/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SingleDegreeFreeGeometricPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartPointLifts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackExists
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkAsPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SingleDegreeFreeLocality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Perfect.SingleDegreeFibre

/-!
# The left derived functor of the pullback, for a source written as a pair

For a morphism of algebraic spaces the pullback of complexes of modules on the small étale sites has
a left derived functor.  This file restates the instance for a source written as a pair `⟨F, hF⟩` of
a sheaf and the proof that it is an algebraic space, the form in which instance search meets it at a
geometric point.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X : AlgebraicSpaces B S hS}

/-- `AlgebraicGeometry.Space.hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy` for a source
written as a pair `⟨F, hF⟩`, for instance search. -/
instance hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy_mkSource
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
    {Y : AlgebraicSpaces B S hS} (f : (⟨F, hF⟩ : AlgebraicSpaces B S hS) ⟶ Y) :
    (smallEtaleModulePullbackOnHomotopy B S hS f).HasLeftDerivedFunctor
      (smallEtaleModuleQuasiIso B S hS Y) :=
  hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS f

end AlgebraicGeometry.Space

end
