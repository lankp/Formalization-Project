/-
Added to AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316, by Pat Lank:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/DatumUniquenessCommShift.lean
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Preliminaries.Categories.Shift.CommShiftTwoOfComparison
public import Preliminaries.CohomologyOnSites.DerivedTensor.DatumUniqueness
public import Preliminaries.CohomologyOnSites.DerivedTensor.Uniqueness
public import Preliminaries.CohomologyOnSites.DerivedTensor.ToTensorCommShiftTwo

/-!
# The comparison of two derived tensor product data commutes with the shifts

Two derived tensor product data on a ringed site (`DCAG.SheafOfModules.DerivedTensorProduct`,
or `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct` over a structure sheaf, Stacks 06YU)
are identified by the unique natural isomorphism `tensorIso` of their bifunctors carrying the
canonical map `toTensor` of Stacks 0FPH of the one to that of the other.  Since each datum's
canonical map commutes with the shifts in each variable (its field `toTensor_commShift₂`), and is
invertible on K-flat complexes, which resolve every complex (Stacks 06YS), the identification
commutes with the shifts in both variables, for the shift coherences `commShift₂` of the two data.

## Main results

* `DCAG.SheafOfModules.DerivedTensorProduct.tensorIso_hom_commShift₂Int`,
  `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.tensorIso_hom_commShift₂Int`: **the
  comparison of two data commutes with the shifts.**  Both are
  `CategoryTheory.NatTrans.commShift₂Int_of_comp_eq`.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPH](https://stacks.math.columbia.edu/tag/0FPH)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open CategoryTheory

universe c u d

namespace DCAG.SheafOfModules.DerivedTensorProduct

open _root_.AlgebraicGeometry

variable {X : AlgebraicGeometry.RingedSite.{c, u, u}}
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{c, u, u} X)]

/-- **The comparison of two data commutes with the shifts in both variables**, for the shift
coherences `commShift₂` of the two data. -/
theorem tensorIso_hom_commShift₂Int (T T' : DerivedTensorProduct.{c, u, u, d} X) :
    letI := T.commShift₂
    letI := T'.commShift₂
    NatTrans.CommShift₂Int (tensorIso T T').hom := by
  let := T.commShift₂
  let := T'.commShift₂
  let : (DCAG.SheafOfModules.Tensor.tensorComplex X.O).CommShift₂Int :=
    Functor.map₂HomologicalComplexReg_commShift₂Int _
  have : NatTrans.CommShift₂Int T.curriedToTensor := T.toTensorCommShift₂
  have : NatTrans.CommShift₂Int T'.curriedToTensor := T'.toTensorCommShift₂
  refine NatTrans.commShift₂Int_of_comp_eq DerivedCategory.Q _ T.curriedToTensor
    T'.curriedToTensor (fun K L ↦ tensorIso_hom_app_app_comp_toTensor T T' K L)
    (fun Y₁ ↦ ?_) (fun Y₂ ↦ ?_)
  · obtain ⟨P, p, hP, hp⟩ := DerivedMonoidalGeneral.exists_kFlat_resolution X.O
      (DerivedCategory.Q.objPreimage Y₁)
    have : IsIso (DerivedCategory.Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ p).2 hp
    have hP' : IsKFlat X.O P := hP
    refine ⟨P, asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso Y₁, ?_⟩
    rw [NatTrans.isIso_iff_isIso_app]
    intro L
    rw [curriedToTensor_app_app, T'.toTensor_eq_comparisonLeft _ _ hP']
    infer_instance
  · obtain ⟨P, p, hP, hp⟩ := DerivedMonoidalGeneral.exists_kFlat_resolution X.O
      (DerivedCategory.Q.objPreimage Y₂)
    have : IsIso (DerivedCategory.Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ p).2 hp
    have hP' : IsKFlat X.O P := hP
    refine ⟨P, asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso Y₂, ?_⟩
    rw [NatTrans.isIso_iff_isIso_app]
    intro K
    change IsIso ((T'.curriedToTensor.app K).app P)
    rw [curriedToTensor_app_app, T'.toTensor_eq_comparisonRight _ _ hP']
    infer_instance

end DCAG.SheafOfModules.DerivedTensorProduct

namespace DCAG.DerivedTensor.RingedSite.DerivedTensorProduct

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (Modules R)]
  [(DCAG.SheafOfModules.Tensor.sheafTensor R).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor R).obj M).Additive]
  [∀ (K L : CochainComplex (Modules R) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor R)
      (ComplexShape.up ℤ)]

/-- **The comparison of two derived tensor products over one structure sheaf commutes with the
shifts in both variables**, for their shift coherences `commShift₂`. -/
theorem tensorIso_hom_commShift₂Int (T T' : DerivedTensorProduct R) :
    letI := T.commShift₂
    letI := T'.commShift₂
    NatTrans.CommShift₂Int (tensorIso R T T').hom := by
  let := T.commShift₂
  let := T'.commShift₂
  let : (DCAG.SheafOfModules.Tensor.tensorComplex R).CommShift₂Int :=
    Functor.map₂HomologicalComplexReg_commShift₂Int _
  have : NatTrans.CommShift₂Int T.curriedToTensor := T.toTensorCommShift₂
  have : NatTrans.CommShift₂Int T'.curriedToTensor := T'.toTensorCommShift₂
  refine NatTrans.commShift₂Int_of_comp_eq DerivedCategory.Q _ T.curriedToTensor
    T'.curriedToTensor (fun K L ↦ tensorIso_hom_app_app_comp_toTensor R T T' K L)
    (fun Y₁ ↦ ?_) (fun Y₂ ↦ ?_)
  · obtain ⟨P, p, hP, hp⟩ :=
      DCAG.DerivedTensor.RingedSite.exists_kFlat_quasiIso R (DerivedCategory.Q.objPreimage Y₁)
    have : IsIso (DerivedCategory.Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ p).2 hp
    have hP' : DCAG.SheafOfModules.KFlat R P := hP
    refine ⟨P, asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso Y₁, ?_⟩
    rw [NatTrans.isIso_iff_isIso_app]
    intro L
    rw [curriedToTensor_app_app, T'.toTensor_eq_comparisonLeft _ _ hP']
    infer_instance
  · obtain ⟨P, p, hP, hp⟩ :=
      DCAG.DerivedTensor.RingedSite.exists_kFlat_quasiIso R (DerivedCategory.Q.objPreimage Y₂)
    have : IsIso (DerivedCategory.Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ p).2 hp
    have hP' : DCAG.SheafOfModules.KFlat R P := hP
    refine ⟨P, asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso Y₂, ?_⟩
    rw [NatTrans.isIso_iff_isIso_app]
    intro K
    change IsIso ((T'.curriedToTensor.app K).app P)
    rw [curriedToTensor_app_app, T'.toTensor_eq_comparisonRight _ _ hP']
    infer_instance

end DCAG.DerivedTensor.RingedSite.DerivedTensorProduct

end
