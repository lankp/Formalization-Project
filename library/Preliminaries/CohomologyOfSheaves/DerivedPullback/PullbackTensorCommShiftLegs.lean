/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorCommShiftLegs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated

/-!
# The comparison of derived and degreewise pullback commutes with the shift

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackNatTrans_commShift`: for a morphism `f` of
  ringed spaces, the comparison `Lf^*(Q M) ⟶ Q(f^* M)` commutes with the shift.

## References

* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

attribute [local instance] HasDerivedCategory.standard

open AlgebraicGeometry.RingedSpace.KFlatDerivedPullback (Modules)
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback
  derivedPullbackComparison pullbackOnHomotopy)
open DCAG.Cohomology.KFlatDerivedPullback (instCommShiftDerivedPullback
  derivedPullbackComparison_commShift)

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.Tensor.ringSheaf

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The comparison `derivedPullbackNatTrans f`, written with the associators of the composites of
functors. -/
def derivedPullbackNatTransAssoc :
    DerivedCategory.Q ⋙ derivedPullback f ⟶ pullbackComplex f ⋙ DerivedCategory.Q :=
  Functor.whiskerRight (DerivedCategory.quotientCompQhIso (Modules Y)).inv
      (derivedPullback f) ≫
    (Functor.associator (HomotopyCategory.quotient (Modules Y) (ComplexShape.up ℤ))
      DerivedCategory.Qh (derivedPullback f)).hom ≫
    Functor.whiskerLeft (HomotopyCategory.quotient (Modules Y) (ComplexShape.up ℤ))
      (derivedPullbackComparison f) ≫
    (Functor.associator (HomotopyCategory.quotient (Modules Y) (ComplexShape.up ℤ))
      ((RingedSpaceModuleAdjunction.modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ))
      DerivedCategory.Qh).inv ≫
    Functor.whiskerRight ((RingedSpaceModuleAdjunction.modulePullback f
      ).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom DerivedCategory.Qh ≫
    (Functor.associator
      ((RingedSpaceModuleAdjunction.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ))
      (HomotopyCategory.quotient (Modules X) (ComplexShape.up ℤ)) DerivedCategory.Qh).hom ≫
    Functor.whiskerLeft
      ((RingedSpaceModuleAdjunction.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ))
      (DerivedCategory.quotientCompQhIso (Modules X)).hom

/-- The transformation `derivedPullbackNatTransAssoc f` is `derivedPullbackNatTrans f`. -/
theorem derivedPullbackNatTransAssoc_eq :
    derivedPullbackNatTransAssoc f = derivedPullbackNatTrans f := by
  unfold derivedPullbackNatTransAssoc derivedPullbackNatTrans
  ext K
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp]
  exact congrArg (fun t ↦ _ ≫ _ ≫ _ ≫ t) (Category.id_comp _)

/-- The comparison `Lf^*(Q M) ⟶ Q(f^* M)`, for complexes `M` of `O_Y`-modules, commutes with the
shift. -/
theorem derivedPullbackNatTrans_commShift :
    letI := instCommShiftDerivedPullback f
    NatTrans.CommShift (derivedPullbackNatTrans f) ℤ := by
  let := instCommShiftDerivedPullback f
  let : (HomotopyCategory.quotient (Modules Y) (ComplexShape.up ℤ)).CommShift ℤ := inferInstance
  let : (DerivedCategory.Qh ⋙ derivedPullback f).CommShift ℤ := inferInstance
  let : (pullbackOnHomotopy f).CommShift ℤ := inferInstance
  let := derivedPullbackComparison_commShift f
  let : NatTrans.CommShift (derivedPullbackNatTransAssoc f) ℤ := by
    unfold derivedPullbackNatTransAssoc
    infer_instance
  exact NatTrans.commShift_of_eq (derivedPullbackNatTransAssoc_eq f).symm

end DCAG.Cohomology.DerivedPullbackTensor

end
