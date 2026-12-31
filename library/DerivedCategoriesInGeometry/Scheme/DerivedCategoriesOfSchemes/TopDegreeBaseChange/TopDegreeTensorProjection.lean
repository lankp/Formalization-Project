/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/TopDegreeTensorProjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCohomologicalDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardBounds
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.HigherDegree.ComplementSheafCohomology
public import SchemeTheory.LimitsOfSchemes.BaseChangeVanishing
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AffineCovering
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackTopDegree
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportClosedSubset.AugmentationInvertedByDerivedFunctor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaQCoh
public import Preliminaries.CohomologyOnSites.DerivedTensor.ShiftedDegreeZero
public import Preliminaries.CohomologyOnSites.DerivedTensor.CohomologyAboveADegree

/-!
# Conclusion (b) of Tag 0EX3: the top higher direct image commutes with tensoring

Let `f : X ⟶ Y` be quasi-compact and quasi-separated and suppose `Rⁱ f_* F = 0` for `i > d` and
every quasi-coherent `F`. Then for quasi-coherent `F` on `X` and `G` on `Y`

`Rᵈ f_*(F ⊗_{𝒪_X} f^* G) ≅ Rᵈ f_* F ⊗_{𝒪_Y} G`.

This is conclusion (b) of [Stacks, Tag 0EX3], for an arbitrary base: applied to the base change
`f'` of a top-degree base-change situation, whose higher direct images vanish above `d` by
conclusion (a), it is (b) for an arbitrary `Y'`.

## The route

The source proves (b) over an affine `Y'` by Eilenberg-Watts. Here the identification is read
off the derived projection formula instead, which holds over an arbitrary base and so needs no
localisation:

* [Stacks, Tag 08EU] (`…ProjectionFormulaQCoh.isIso_projectionFormulaMap_of_isDQCoh`) gives
  `Rf_*(F[0]) ⊗^L G[0] ≅ Rf_*(F[0] ⊗^L Lf^*(G[0]))`;
* on the left, `Rf_*(F[0])` lives in degrees `≤ d`, so `Hᵈ` of its tensor product with `G[0]`
  only sees `τ_{≥ d} Rf_*(F[0]) = Rᵈ f_* F[-d]` ([Stacks, Tag 0DIV]), whose tensor product with
  `G[0]` has `Hᵈ = Rᵈ f_* F ⊗ G` (the degree-zero read-off of the derived tensor product, shifted);
* on the right, `F[0] ⊗^L Lf^*(G[0])` lives in degrees `≤ 0` with `H⁰ = F ⊗ f^* G`, and
  `Hᵈ(Rf_* -)` only sees `H⁰` of such a complex
  (`isIso_homology_derivedPushforward_map_of_isIso_homology_zero`).

Every arrow is canonical: the projection-formula morphism of [Stacks, Tag 0B53], the truncation
`K ⟶ τ_{≥ d} K`, the comparison from derived to ordinary pullback, and the comparison
`A[0] ⊗^L B[0] ⟶ (A ⊗ B)[0]` from derived to ordinary tensor product.

## Implementation notes

The module categories are written `SheafOfModules.{u} (structureSheafRing X.toRingedSpace)`
rather than `X.Modules`, the spelling at which the derived pushforward, the derived pullback and
the projection formula are stated; the vanishing hypothesis keeps the `X.Modules` spelling of
[Stacks, Tag 0EX3] (2) and is applied across the two in argument position. Instance search does
not see that `IsLE` and `IsQuasicoherent` instances at one spelling are instances at the other,
so they are passed explicitly (`isLE_singleFunctor_zero`, `‹_›`).

## References

* [Stacks Project, Tag 0EX3](https://stacks.math.columbia.edu/tag/0EX3)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 0DIV](https://stacks.math.columbia.edu/tag/0DIV)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite
open DerivedCategory CategoryTheory.Pretriangulated

universe u d

noncomputable section

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] DCAG.Cohomology.ProjectionFormulaPerfect.hasSheafifyOpens
  DCAG.Cohomology.ProjectionFormulaPerfect.wEqualsLocallyBijectiveOpens

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A module placed in degree `0` has quasi-coherent cohomology sheaves as soon as the module is
quasi-coherent. -/
theorem isDQCoh_singleFunctor {Z : Scheme.{u}} (M : Z.Modules) (hM : M.IsQuasicoherent) :
    DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing Z.toRingedSpace)
      ((singleFunctor Z.Modules 0).obj M) := by
  intro i
  have hP := AlgebraicGeometry.containsZero_isQuasicoherent Z
  change ((homologyFunctor Z.Modules i).obj ((singleFunctor Z.Modules 0).obj M)).IsQuasicoherent
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · exact (SheafOfModules.isQuasicoherent Z.ringCatSheaf).prop_of_isZero
      (DerivedCategory.isZero_of_isGE ((singleFunctor Z.Modules 0).obj M) 0 i hi)
  · exact (SheafOfModules.isQuasicoherent Z.ringCatSheaf).prop_of_iso
      ((singleFunctorCompHomologyFunctorIso _ 0).app M).symm hM
  · exact (SheafOfModules.isQuasicoherent Z.ringCatSheaf).prop_of_isZero
      (DerivedCategory.isZero_of_isLE ((singleFunctor Z.Modules 0).obj M) 0 i hi)

end DCAG.AlgebraicGeometry.TopDegreeBaseChange
