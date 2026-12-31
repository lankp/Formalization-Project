/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorBaseChangeFirstVariable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.BaseChangeRestriction
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorCounitDevissage

/-!
# Derived and ordinary tensor products of a bimodule with property (P)

Let `N'` be a differential graded `(B, C)`-bimodule such that
`(A ⊗_R B)_B ⊗_B^𝐋 N' ⟶ (A ⊗_R B)_B ⊗_B N'` is an isomorphism. Then `P ⊗_B^𝐋 N' ⟶ P ⊗_B N'` is an
isomorphism for every differential graded `(A, B)`-bimodule `P` with property (P) as a module over
`Aᵒᵖ ⊗_R B`.

## Main results

* `DifferentialGraded.Bimodule.isIso_derivedTensorFunctorCounit_app_rightModule_of_propertyP`: the
  statement above.

## References

* [Stacks Project, Tag 0BZ5](https://stacks.math.columbia.edu/tag/0BZ5), the first half of the
  proof. -/

@[expose] public noncomputable section

open CategoryTheory
open scoped DirectSum

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule DifferentialGradedAlgebra

variable {R : Type u} [CommRing R] {A B C : DifferentialGradedAlgebra R}

/-- If `(A ⊗_R B)_B ⊗_B^𝐋 N' ⟶ (A ⊗_R B)_B ⊗_B N'` is an isomorphism, then so is
`X_B ⊗_B^𝐋 N' ⟶ X_B ⊗_B N'` for every module `X` over `Aᵒᵖ ⊗_R B` with property (P). -/
theorem isIso_derivedTensorFunctorCounit_app_restrictScalars_of_propertyP (N' : Bimodule B C)
    (hbase : IsIso ((derivedTensorFunctorCounit N').app
      ((toHomotopyCategory B).obj (baseChangeModule A B))))
    {X : DifferentialGradedModule (tensorAlgebra A B)} (F : PropertyPFiltration X) :
    IsIso ((derivedTensorFunctorCounit N').app
      ((toHomotopyCategory B).obj (ofTensorRightModule A B X))) := by
  classical
  set φ := tensorIncludeRightHom (oppAlgebra A) B with hφ
  refine PropertyPFiltration.induction
    (fun Y ↦ IsIso ((derivedTensorFunctorCounit N').app
      ((toHomotopyCategory B).obj (restrictScalars φ Y))))
    (fun e h ↦ isIso_derivedTensorFunctorCounit_app_of_iso N'
      ((restrictScalarsFunctor φ).mapIso e) h)
    (fun ι k ↦ ?_) (fun ι _ N hN ↦ ?_) (fun i p hip hK hM ↦ ?_) (fun i p hip hK hL ↦ ?_) F
  · refine isIso_derivedTensorFunctorCounit_app_of_iso N'
      (baseChangeDirectSumShiftsIso A B k).symm ?_
    exact isIso_derivedTensorFunctorCounit_app_directSumObj N' _
      (fun i ↦ isIso_derivedTensorFunctorCounit_app_shiftObj N' _ (k i) hbase)
  · refine isIso_derivedTensorFunctorCounit_app_of_iso N'
      (restrictScalarsDirectSumObjIso φ N).symm ?_
    exact isIso_derivedTensorFunctorCounit_app_directSumObj N' _ hN
  · exact isIso_derivedTensorFunctorCounit_app_middle_of_admissible N'
      (restrictScalarsHom φ i) (restrictScalarsHom φ p)
      (restrictScalarsHom_isAdmissibleShortExact φ i p hip) hK hM
  · exact isIso_derivedTensorFunctorCounit_app_quotient_of_admissible N'
      (restrictScalarsHom φ i) (restrictScalarsHom φ p)
      (restrictScalarsHom_isAdmissibleShortExact φ i p hip) hK hL

/-- If `(A ⊗_R B)_B ⊗_B^𝐋 N' ⟶ (A ⊗_R B)_B ⊗_B N'` is an isomorphism, then so is
`P ⊗_B^𝐋 N' ⟶ P ⊗_B N'` for every differential graded `(A, B)`-bimodule `P` with property (P). -/
theorem isIso_derivedTensorFunctorCounit_app_rightModule_of_propertyP (N' : Bimodule B C)
    (hbase : IsIso ((derivedTensorFunctorCounit N').app
      ((toHomotopyCategory B).obj (baseChangeModule A B))))
    (P : Bimodule A B) (hP : Nonempty (PropertyPFiltration (toTensorModule A B P))) :
    IsIso ((derivedTensorFunctorCounit N').app ((toHomotopyCategory B).obj P.rightModule)) :=
  isIso_derivedTensorFunctorCounit_app_of_iso N' (ofTensorRightModuleToTensorIso A B P)
    (isIso_derivedTensorFunctorCounit_app_restrictScalars_of_propertyP N' hbase hP.some)

end DifferentialGraded.Bimodule

end
