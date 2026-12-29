/-
Added to AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316, by Pat Lank:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ToTensorCurriedCommShift.lean
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Preliminaries.Categories.Localization.BifunctorCommShiftTwoOfResolution
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorCommShiftTwo

/-!
# The canonical map to the total tensor complex commutes with the shifts

Let `(C, O)` be a ringed site whose morphisms, structure sheaf and modules lie in one universe.
The canonical map `Q K ⊗^L Q L ⟶ Q Tot(K ⊗_O L)` of Stacks 0FPH, `DCAG.SheafOfModules.toTensor`,
commutes with the shifts in each variable: those of the derived tensor product
`DCAG.SheafOfModules.derivedTensorBifunctor` on the source, descended from the total complex
along the K-flat complexes, and Mathlib's commutation of the total complex with the shifts, with
its signs, on the target.

The bifunctor is the descent of the total tensor product along the K-flat complexes in the
first variable, and on a K-flat first factor the canonical map is the K-flat comparison, which is
the lifting isomorphism of that descent; the statement is then
`CategoryTheory.Localization.commShift₂Int_of_lifting₂`, along the K-flat resolutions of
Stacks 06YS.

## Main results

* `DCAG.SheafOfModules.toTensorCurried_commShift₂Int`: **the canonical map commutes with the
  shifts in each variable.**

## References

* [Stacks Project, Tag 0FPH](https://stacks.math.columbia.edu/tag/0FPH)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open CategoryTheory

universe c u d

namespace DCAG.SheafOfModules

variable (X : AlgebraicGeometry.RingedSite.{c, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{c, u, u, u, u} X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{c, u, u, u, u} X.O).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{c, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]
  [HasDerivedCategory.{d}
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{c, u, u} X.O))]

/-- **The canonical map `Q K ⊗^L Q L ⟶ Q Tot(K ⊗_O L)` of Stacks 0FPH commutes with the shifts
in each variable**, for the shift coherence
`DCAG.SheafOfModules.derivedTensorBifunctor_commShift₂Int` of the derived tensor product and
Mathlib's of the total tensor complex. -/
theorem toTensorCurried_commShift₂Int :
    letI : (DCAG.SheafOfModules.Tensor.tensorComplex X.O).CommShift₂Int :=
      Functor.map₂HomologicalComplexReg_commShift₂Int _
    NatTrans.CommShift₂Int (toTensorCurried X) :=
  letI := derivedTensorBifunctorLifting X
  Localization.commShift₂Int_of_lifting₂ (kFlatComplexes X).ι DerivedCategory.Q
    DerivedCategory.Q (kFlatComplexQuasiIso X)
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    (DCAG.SheafOfModules.Tensor.tensorComplex X.O ⋙
      (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
    (derivedTensorBifunctor X) _
    (fun A L ↦ by
      have hA : IsKFlat X.O A.1 := A.2
      have h := toTensor_comp_of_kFlat X hA (𝟙 A.1) L
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
        Category.comp_id] at h
      exact h)
    (fun K ↦ ⟨⟨kFlatRes X K, isKFlat_kFlatRes X K⟩, kFlatResMap X K,
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance⟩)

end DCAG.SheafOfModules

end
