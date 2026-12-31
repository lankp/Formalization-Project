/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ProjectionFormulaStrictlyPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaUnitShifts
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ComponentwiseInvertibilityOnStrictlyPerfect

/-!
# The projection formula for strictly perfect complexes

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. If `P` is a strictly perfect complex
of `O_Y`-modules, then `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` is an isomorphism for `K = P` and every
`E` in `D(O_X)`. This holds for the shifts of `O_Y`, and both sides are exact functors of `K`.

## Main definitions

* `DCAG.Cohomology.ProjectionFormulaPerfect.projectionFormulaTransformation`: the projection
  morphism as a natural transformation in `K`.

## Main results

* `DCAG.Cohomology.ProjectionFormulaPerfect.isIso_projectionFormulaMap_of_isStrictlyPerfect`: the
  statement.

## References

* [Stacks Project, Tag 0B54](https://stacks.math.columbia.edu/tag/0B54)
* [Stacks Project, Tag 08C4](https://stacks.math.columbia.edu/tag/08C4)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction StrictlyPerfect
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.DerivedProjectionFormula
open DCAG.DerivedTensor.RingedSite

universe u

noncomputable section

namespace DCAG.Cohomology.ProjectionFormulaPerfect

attribute [local instance] HasDerivedCategory.standard
attribute [local implicit_reducible] structureSheafRing
  StrictlyPerfect.structureSheafOfRings CategoryTheory.sheafCompose
  DCAG.SheafOfModules.Tensor.ringSheaf
attribute [local instance_reducible] AlgebraicGeometry.SheafedSpace.sheaf

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The functor `K ↦ Rf_* E ⊗^L K`. It is reducible since it only abbreviates a value of a
bifunctor. -/
abbrev projectionFormulaSource
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) :=
  (derivedTensorProductFunctor Y.sheaf).obj ((derivedPushforward f).obj E)

/-- The functor `K ↦ Rf_*(E ⊗^L Lf^* K)`. It is reducible since it only abbreviates a composite of
functors. -/
abbrev projectionFormulaTarget
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) :=
  derivedPullback f ⋙ (derivedTensorProductFunctor X.sheaf).obj E ⋙ derivedPushforward f

/-- The projection morphism `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` as a natural transformation in
`K`. -/
@[stacks 0B53 "natural in the second variable"]
def projectionFormulaTransformation
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    projectionFormulaSource f E ⟶ projectionFormulaTarget f E where
  app := projectionFormulaMap f E
  naturality _ _ k := projectionFormulaMap_natural_right f E k

/-- The component of `projectionFormulaTransformation f E` at `K` is
`projectionFormulaMap f E K`. -/
@[simp]
lemma projectionFormulaTransformation_app
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :
    (projectionFormulaTransformation f E).app K = projectionFormulaMap f E K :=
  rfl

section Exactness

variable (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))

/-- The functor `K ↦ Rf_*(E ⊗^L Lf^* K)` commutes with the shift. -/
@[instance_reducible]
def projectionFormulaTargetCommShift : (projectionFormulaTarget f E).CommShift ℤ :=
  letI : ((derivedTensorProductFunctor X.sheaf).obj E).CommShift ℤ :=
    (canonicalDerivedTensorProduct X.sheaf).commShift_right _
  letI := derivedPushforwardCommShift f
  Functor.CommShift.comp _ _

/-- The target functor is exact: it is a composite of three exact functors. -/
theorem projectionFormulaTarget_isTriangulated :
    letI := projectionFormulaTargetCommShift f E
    (projectionFormulaTarget f E).IsTriangulated :=
  letI : ((derivedTensorProductFunctor X.sheaf).obj E).CommShift ℤ :=
    (canonicalDerivedTensorProduct X.sheaf).commShift_right _
  letI : ((derivedTensorProductFunctor X.sheaf).obj E).IsTriangulated :=
    (canonicalDerivedTensorProduct X.sheaf).exact_right _
  letI := derivedPushforwardCommShift f
  letI := derivedPushforward_isTriangulated f
  letI : ((derivedTensorProductFunctor X.sheaf).obj E ⋙ derivedPushforward f).CommShift ℤ :=
    Functor.CommShift.comp _ _
  inferInstance

/-- Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. For a strictly perfect complex `P`
of `O_Y`-modules and `E` in `D(O_X)`, the morphism `Rf_* E ⊗^L P ⟶ Rf_*(E ⊗^L Lf^* P)` is an
isomorphism. -/
theorem isIso_projectionFormulaMap_of_isStrictlyPerfect
    (P : CochainComplex (OXMod.{u, u} Y) ℤ) (hP : IsStrictlyPerfect P) :
    IsIso (projectionFormulaMap f E (DerivedCategory.Q.obj P)) :=
  isIso_projectionFormulaMap_of_iso_right f E
    ((shiftFunctorZero _ ℤ).app (DerivedCategory.Q.obj P))
    (DCAG.Cohomology.StrictlyPerfectInvertibility.isIso_app_of_isStrictlyPerfect
      (projectionFormulaSource f E) (projectionFormulaTarget f E)
      ((canonicalDerivedTensorProduct Y.sheaf).commShift_right _)
      (projectionFormulaTargetCommShift f E)
      ((canonicalDerivedTensorProduct Y.sheaf).exact_right _)
      (projectionFormulaTarget_isTriangulated f E)
      (projectionFormulaTransformation f E)
      (fun i n ↦ isIso_projectionFormulaMap_of_iso_right f E
        ((((DerivedCategory.singleFunctors (OXMod.{u, u} Y)).shiftIso n (i - n) i
          (by lia)).app (structureModule Y)).symm)
        (isIso_projectionFormulaMap_singleUnit_degree f E (i - n)))
      P hP 0)

end Exactness

end DCAG.Cohomology.ProjectionFormulaPerfect

end

end
