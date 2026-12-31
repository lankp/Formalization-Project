/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DerivedStalk/ClosedImmersionPushforwardUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbedding

/-!
# The derived-pushforward comparison, read through `Ri_* ≅ i_*`

Let `i : Z ⟶ X` be a morphism of ringed spaces along which pushforward of sheaves of modules is
exact, for instance a closed immersion (Stacks 08KS). Then `Ri_*` is isomorphic to the functor
`i_*` induces on derived categories, by
`DCAG.ClosedImmersion.derivedPushforwardIsoMapDerivedCategory`. This file shows that this
isomorphism carries the comparison
`DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardUnit` of the chosen total
right derived functor to the factorization `Functor.mapDerivedCategoryFactorsh` of the induced
functor.

## Main results

* `DCAG.ClosedImmersion.derivedPushforwardUnit_app_comp_derivedPushforwardIsoMapDerivedCategory`:
  the comparison `i_* K ⟶ Ri_* K` out of the homotopy category, followed by the isomorphism
  `Ri_* ≅ i_*`, is the factorization of `i_*` on derived categories.

## Implementation notes

The proof closes `φ ≫ 𝟙 _ = φ` with `simp`: `rw [Category.comp_id]` does not find the pattern,
because the identity's object is spelled through `Functor.mapDerivedCategory` of the pushforward
and the `Category` instance `rw` matches at reducible transparency is not the one the goal
carries.

## References

* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

noncomputable section

namespace DCAG.ClosedImmersion

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The canonical map `i_* K ⟶ Ri_* K` of the chosen total right derived functor, followed by the
isomorphism `Ri_* ≅ i_*` of `derivedPushforwardIsoMapDerivedCategory`, is the factorization of
`i_*` through the localization of the homotopy category. -/
theorem derivedPushforwardUnit_app_comp_derivedPushforwardIsoMapDerivedCategory
    {Z X : RingedSpace.{u, u}} (i : Z ⟶ X)
    [PreservesFiniteColimits (modulePushforward i)]
    (M : HomotopyCategory (SheafOfModules.{u} (structureSheafRing Z)) (ComplexShape.up ℤ)) :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardUnit i).app M ≫
        (derivedPushforwardIsoMapDerivedCategory i).hom.app (DerivedCategory.Qh.obj M) =
      (modulePushforward i).mapDerivedCategoryFactorsh.inv.app M := by
  rw [derivedPushforwardIsoMapDerivedCategory, Iso.symm_hom,
    ← mapDerivedCategoryIsoTotalRightDerived_fac_app (modulePushforward i) M,
    Category.assoc, Iso.hom_inv_id_app]
  simp

end DCAG.ClosedImmersion

end

end
