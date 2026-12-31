/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/RelativeTorIndependentBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.SpecFieldDerivedPullback
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons

/-!
# Restriction to an open subscheme is derived pullback

Restriction of modules to an open subscheme is exact, so it induces a functor on derived categories.
This functor is the derived pullback along the open immersion.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.derivedRestrictIsoDerivedPullback`: the comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace Scheme.Modules

/-- Restriction to an open subscheme on derived categories is isomorphic to the derived pullback
along the open immersion. -/
def derivedRestrictIsoDerivedPullback {W Z : Scheme.{u}} (j : W ⟶ Z)
    [IsOpenImmersion j] :
    (restrictFunctor j).mapDerivedCategory ≅ derivedPullback j.toLRSHom.toShHom := by
  let : (pullback j).Additive := Functor.additive_of_iso (restrictFunctorIsoPullback j)
  let : PreservesFiniteLimits (pullback j) :=
    preservesFiniteLimits_of_natIso (restrictFunctorIsoPullback j)
  let : PreservesFiniteColimits (pullback j) :=
    preservesFiniteColimits_of_natIso (restrictFunctorIsoPullback j)
  let : PreservesFiniteLimits
      (RingedSpaceModuleAdjunction.modulePullback j.toLRSHom.toShHom) := by
    change PreservesFiniteLimits (pullback j); infer_instance
  let : PreservesFiniteColimits
      (RingedSpaceModuleAdjunction.modulePullback j.toLRSHom.toShHom) := by
    change PreservesFiniteColimits (pullback j); infer_instance
  exact DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso
      (restrictFunctor j) (pullback j) (restrictFunctorIsoPullback j) ≪≫
    (AlgebraicGeometry.SpecField.derivedPullbackMapDerivedIso j.toLRSHom.toShHom).symm

end Scheme.Modules

end AlgebraicGeometry

end
