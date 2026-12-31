/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ProjectionFormulaUnitShifts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftTwo
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.UnitComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaInvertibility
public import Preliminaries.CohomologyOfSheaves.DerivedQCoh.StructureSheafAsADerivedUnit
public import Preliminaries.CohomologyOfSheaves.ProjectionFormulaMap.Basic
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftUnitorNaturality
public import Preliminaries.DerivedCategories.Shift.TensorRightOfShiftedUnit
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Preliminaries.SheavesOfModules.TensorAndDuals.FlatPullback
public import Preliminaries.SheavesOfModules.TensorExactness
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# The projection formula for shifts of the structure sheaf

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. If `- ⊗^L K` and `- ⊗^L Lf^* K` are
equivalences, then `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` is an isomorphism for every `E` in `D(O_X)`.
This applies to the shifts of `O_Y`.

## Main definitions

* `DCAG.Cohomology.DerivedProjectionFormula.pullbackUnitShiftIso`: the isomorphism
  `Lf^*(O_Y[m]) ≅ O_X[m]`.

## Main results

* `DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_of_isEquivalence`: the
  general statement.
* `DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_unitShift`,
  `DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_singleUnit_degree`: the case
  of `O_Y[m]`.

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open scoped CategoryTheory.Prod

universe u

namespace DCAG.Cohomology.DerivedProjectionFormula

attribute [local instance] HasDerivedCategory.standard

/-! ### Objects by which tensoring is an equivalence -/

section General

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- If `- ⊗^L K` is an equivalence of `D(O_Y)` and `- ⊗^L Lf^* K` is an equivalence of `D(O_X)`,
then `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` is an isomorphism for every `E` in `D(O_X)`. -/
theorem isIso_projectionFormulaMap_of_isEquivalence
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
    (hY : (DCAG.ProjectionFormula.tensorRightOf
      (Functor.uncurry.obj (derivedTensorProductFunctor Y.sheaf)) K).IsEquivalence)
    (hX : (DCAG.ProjectionFormula.tensorRightOf
      (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf))
      ((derivedPullback f).obj K)).IsEquivalence) :
    IsIso (projectionFormulaMap f E K) :=
  @DCAG.ProjectionFormula.isIso_adjunctionTensorMap _ _ _ _ _ _ (derivedAdjunction f)
    (Functor.uncurry.obj (derivedTensorProductFunctor Y.sheaf))
    (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf))
    (pullbackTensorComparison f) E K hY hX
    (fun M ↦ ((DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso f).app
      (M, K)).isIso_hom)

end General

/-! ### Shifts of the structure sheaf -/

section OneSpace

variable (Z : RingedSpace.{u, u})
  [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The functor `- ⊗^L O_Z[m]` is an equivalence of `D(O_Z)`. It is isomorphic to the shift by
`m`. -/
theorem isEquivalence_tensorRight_unitShift (m : ℤ) :
    (DCAG.ProjectionFormula.tensorRightOf
      (Functor.uncurry.obj (derivedTensorProductFunctor Z.sheaf))
      ((singleUnit Z)⟦m⟧)).IsEquivalence :=
  have := DerivedPullbackTensor.derivedTensorCommShift₂Int Z
  Functor.isEquivalence_tensorRightOf_shiftedUnit (derivedTensorProductFunctor Z.sheaf)
    (singleUnit Z) (DCAG.RingedSpace.derivedTensorRightUnitorNatIso Z) m

end OneSpace

/-! ### The projection morphism at shifts of the structure sheaf -/

section Main

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The isomorphism `Lf^*(O_Y[m]) ≅ O_X[m]`, for a morphism `f : X ⟶ Y` of ringed spaces. -/
def pullbackUnitShiftIso (m : ℤ) :
    (derivedPullback f).obj ((singleUnit Y)⟦m⟧) ≅ (singleUnit X)⟦m⟧ :=
  ((derivedPullback f).commShiftIso m).app (singleUnit Y) ≪≫
    (shiftFunctor _ m).mapIso (DCAG.Cohomology.DerivedPullbackUnit.derivedPullbackUnitIso f)

/-- Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. For every `E` in `D(O_X)` and
every integer `m`, the morphism `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` is an isomorphism for
`K = O_Y[m]`. -/
@[stacks 08EU "shifts of the structure sheaf"]
theorem isIso_projectionFormulaMap_unitShift
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) (m : ℤ) :
    IsIso (projectionFormulaMap f E ((singleUnit Y)⟦m⟧)) :=
  isIso_projectionFormulaMap_of_isEquivalence f E _
    (isEquivalence_tensorRight_unitShift Y m)
    (Functor.isEquivalence_tensorRightOf_of_iso (derivedTensorProductFunctor X.sheaf)
      (pullbackUnitShiftIso f m) (isEquivalence_tensorRight_unitShift X m))

/-- The morphism `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` is an isomorphism if `K` is the structure sheaf
`O_Y` placed in a degree `i`. -/
theorem isIso_projectionFormulaMap_singleUnit_degree
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) (i : ℤ) :
    IsIso (projectionFormulaMap f E
      ((DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) i).obj
        (SheafOfModules.unit (structureSheafRing Y)))) :=
  isIso_projectionFormulaMap_of_iso_right f E
    (((DerivedCategory.singleFunctors (SheafOfModules.{u} (structureSheafRing Y))).shiftIso
      (-i) i 0 (by lia)).app (SheafOfModules.unit (structureSheafRing Y)))
    (isIso_projectionFormulaMap_unitShift f E (-i))

end Main

end DCAG.Cohomology.DerivedProjectionFormula

end
