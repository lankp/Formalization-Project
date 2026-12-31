/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/OpenImmersionRestrictionNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Comma.Over.EssentiallySmall
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChangeDerived
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionUnconditional
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.GenerationCriteria
public import Preliminaries.CommutativeAlgebra.Unramified.Properties
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryFactorshQuotient
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.ModulesOnSites.Sites.Cocontinuous.LowerShriekExactness
public import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.Topologies.Etale
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import Preliminaries.Topology.Separation.IsolatedPoint

/-!
# Isomorphisms of exact functors on derived categories

## Main definitions

* `DCAG.Homology.mapDerivedCategoryIsoOfIso`: an isomorphism `F ≅ G` of exact functors induces an
  isomorphism `D(F) ≅ D(G)`.

## Main results

* `DCAG.Homology.isLeftDerivedFunctor_mapDerivedCategoryFactorsh`: the functor that an exact functor
  induces on derived categories is a left derived functor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Homology

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasDerivedCategory.{w₃} C]

/-! ### The universal property of the two comparisons -/

/-- The functor that an exact functor induces on derived categories is a left derived functor. -/
instance isLeftDerivedFunctor_mapDerivedCategoryFactorsh (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    F.mapDerivedCategory.IsLeftDerivedFunctor F.mapDerivedCategoryFactorsh.hom
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) :=
  Functor.isLeftDerivedFunctor_of_inverts _ _ F.mapDerivedCategoryFactorsh

/-! ### Change of functor -/

/-- An isomorphism of exact functors induces an isomorphism of the functors that they induce on
derived categories. -/
def mapDerivedCategoryIsoOfIso (F G : A ⥤ B) [instFa : F.Additive] [instGa : G.Additive]
    [instFl : PreservesFiniteLimits F] [instFc : PreservesFiniteColimits F]
    [instGl : PreservesFiniteLimits G] [instGc : PreservesFiniteColimits G] (e : F ≅ G) :
    F.mapDerivedCategory ≅ G.mapDerivedCategory :=
  leftDerivedIsoMapDerivedCategoryOfIso F G F.mapDerivedCategory
    F.mapDerivedCategoryFactorsh.hom e

end DCAG.Homology

end
