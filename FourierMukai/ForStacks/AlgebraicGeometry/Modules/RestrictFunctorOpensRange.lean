/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryComparisons
import StacksFrontier.AlgebraicGeometry.Duality.OpenImmersion.SheafHomSchemeIsoModel

/-!
# Restriction along an open immersion, through its image, on derived categories

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.restrictFunctorMapDerivedCategoryIsoOpensRange`: restriction
  along an open immersion $j \colon U \to X$ is restriction to the open subscheme $j(U)$
  followed by restriction along the isomorphism $U \cong j(U)$, on derived categories.

## Implementation notes

The derived categories are the standard model.
-/

open CategoryTheory CategoryTheory.Limits

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- Restriction along an open immersion $j \colon U \to X$ is restriction to the open subscheme
$j(U)$ of $X$ followed by restriction along the isomorphism $U \cong j(U)$, on derived
categories. -/
def restrictFunctorMapDerivedCategoryIsoOpensRange :
    (Scheme.Modules.restrictFunctor j).mapDerivedCategory ≅
      (Scheme.Modules.restrictFunctor j.opensRange.ι).mapDerivedCategory ⋙
        (Scheme.Modules.restrictFunctor j.isoOpensRange.hom).mapDerivedCategory :=
  Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
      (Scheme.Modules.restrictFunctorCongr j.isoOpensRange_hom_ι.symm ≪≫
        Scheme.Modules.restrictFunctorComp _ _) ≪≫
    Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _

end AlgebraicGeometry.Scheme.Modules
