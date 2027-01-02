/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedSupport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import TriangulatedCategories.Defs
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.PointTransformation
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CompactlySupportedCohomology.ProperPushforwardCoherent
import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# The structure sheaf of a closed subscheme as a complex

Let $i \colon W \to Z$ be a closed immersion.

## Main results

* `DCAG.Duality.derivedSupp_derivedPushforward_derivedUnitObject`: the support of
$\mathbf{R}i_*\mathcal{O}_W$
  is the image of $i$.
* `DCAG.Duality.boundedCoherentDerived_derivedPushforward_derivedUnitObject`: on a noetherian scheme
it is
  bounded with coherent cohomology.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.Duality

variable {W Z : Scheme.{u}} (i : W ⟶ Z) [IsClosedImmersion i]

/-- The support of $\mathbf{R}i_*\mathcal{O}_W$ is the image of the closed immersion $i$. -/
theorem derivedSupp_derivedPushforward_derivedUnitObject :
    Scheme.Modules.derivedSupp ((Scheme.Modules.derivedPushforward i).obj (derivedUnitObject W)) =
      Set.range i := by
  let e := DCAG.AlgebraicGeometry.AffinePushforwardTExactness.derivedPushforwardSingleIso i 0
    (SheafOfModules.unit W.ringCatSheaf)
    (DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit W)
  refine (Scheme.Modules.derivedSupp_eq_of_iso (X := Z) e.symm).trans ?_
  refine (Scheme.Modules.derivedSupp_singleFunctor_obj (X := Z) _).trans ?_
  exact DCAG.Chow.supp_pushforwardStructureSheaf i

/-- The complex $\mathbf{R}i_*\mathcal{O}_W$ on a noetherian scheme is bounded with coherent
cohomology. -/
theorem boundedCoherentDerived_derivedPushforward_derivedUnitObject [IsNoetherian Z] :
    boundedCoherentDerived Z ((Scheme.Modules.derivedPushforward i).obj (derivedUnitObject W)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian i
  have := QuasiCompact.compactSpace_of_compactSpace i
  have : IsNoetherian W := {}
  exact mem_boundedCoherentDerived_derivedPushforward i _
    (boundedCoherentDerived_single
      (DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent W))

end DCAG.Duality
