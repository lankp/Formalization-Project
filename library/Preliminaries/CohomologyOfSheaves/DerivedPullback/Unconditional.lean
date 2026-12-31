/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/Unconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional

/-!
# K-flat complexes compute the derived pullback

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The canonical comparison from the
derived pullback `Lf^*` to degreewise pullback is an isomorphism at each K-flat complex.

## Main results

* `DCAG.Cohomology.KFlatDerivedPullback.comp_isLeftDerivedFunctor`: the composite `Lf^* ⋙ Rf_*` is a
  left derived functor.
* `DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_isKFlat`,
  `DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat`: the
  comparison is an isomorphism at each K-flat complex.

## References

* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open RingedSpaceModuleAdjunction

namespace DCAG.Cohomology.KFlatDerivedPullback

universe w₁ w₂ u

noncomputable section

attribute [local instance] HasDerivedCategory.standard

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The composite `Lf^* ⋙ Rf_*` is a left derived functor of `Q ⋙ f^*` followed by `Rf_*`. -/
instance comp_isLeftDerivedFunctor :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f ⋙
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).IsLeftDerivedFunctor
      ((Functor.associator DerivedCategory.Qh
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
          (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f)).inv ≫
        Functor.whiskerRight
          (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f)
          (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f))
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)) :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.comp_isLeftDerivedFunctor f (IsKFlat Y)
    (hasResolutions_isKFlat Y)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackInvertsQuasiIso_isKFlat f)

/-- The canonical comparison from `Lf^*` to degreewise pullback is an isomorphism at each K-flat
object of the homotopy category of `O_Y`-modules. -/
theorem isIso_derivedPullbackComparison_app_of_isKFlat
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y))]
    (K : HomotopyCategory (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
    (hK : IsKFlat Y K) :
    IsIso ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f).app K) :=
  LeftDerivedByResolutions.isIso_app_of_resolutions
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
    (IsKFlat Y) (hasResolutions_isKFlat Y)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy f)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackInvertsQuasiIso_isKFlat f)
      DerivedCategory.Qh
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f) K hK

/-- The canonical comparison `Lf^* K ⟶ f^* K` is an isomorphism for each K-flat complex `K` of
`O_Y`-modules. -/
@[stacks 06YJ "computation on K-flat complexes"]
theorem isIso_derivedPullbackComparison_app_of_kFlat
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y))]
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ) (hK : KFlatComplex Y K) :
    IsIso ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f).app
      ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
        (ComplexShape.up ℤ)).obj K)) :=
  isIso_derivedPullbackComparison_app_of_isKFlat f _ hK

end

end DCAG.Cohomology.KFlatDerivedPullback

add_to_stacks 06YJ "the derived pullback functor"
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback

add_to_stacks 06YJ "canonical comparison"
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison

end
