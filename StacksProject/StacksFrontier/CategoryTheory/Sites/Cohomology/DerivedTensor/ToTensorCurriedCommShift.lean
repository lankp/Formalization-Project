/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.CategoryTheory.Localization.BifunctorCommShiftTwoOfResolution
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BifunctorCommShiftTwo

/-!
# The canonical map to the total tensor complex commutes with the shifts

Let `(C, O)` be a ringed site whose morphisms, structure sheaf and modules lie in one universe.
The canonical map `Q K ⊗^L Q L ⟶ Q Tot(K ⊗_O L)` of Stacks 0FPH, `Stacks.SheafOfModules.toTensor`,
commutes with the shifts in each variable: those of the derived tensor product
`Stacks.SheafOfModules.derivedTensorBifunctor` on the source, descended from the total complex
along the K-flat complexes, and Mathlib's commutation of the total complex with the shifts, with
its signs, on the target.

The bifunctor is the descent of the total tensor product along the K-flat complexes in the
first variable, and on a K-flat first factor the canonical map is the K-flat comparison, which is
the lifting isomorphism of that descent; the statement is then
`CategoryTheory.Localization.commShift₂Int_of_lifting₂`, along the K-flat resolutions of
Stacks 06YS.

## Main results

* `Stacks.SheafOfModules.toTensorCurried_commShift₂Int`: **the canonical map commutes with the
  shifts in each variable.**

## References

* [Stacks Project, Tag 0FPH](https://stacks.math.columbia.edu/tag/0FPH)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open CategoryTheory

universe c u d

namespace Stacks.SheafOfModules

variable (X : AlgebraicGeometry.RingedSite.{c, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Stacks.SheafOfModules.Tensor.sheafTensor.{c, u, u, u, u} X.O).Additive]
  [∀ M, ((Stacks.SheafOfModules.Tensor.sheafTensor.{c, u, u, u, u} X.O).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{c, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Stacks.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]
  [HasDerivedCategory.{d}
    (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{c, u, u} X.O))]

/-- **The canonical map `Q K ⊗^L Q L ⟶ Q Tot(K ⊗_O L)` of Stacks 0FPH commutes with the shifts
in each variable**, for the shift coherence
`Stacks.SheafOfModules.derivedTensorBifunctor_commShift₂Int` of the derived tensor product and
Mathlib's of the total tensor complex. -/
theorem toTensorCurried_commShift₂Int :
    letI : (Stacks.SheafOfModules.Tensor.tensorComplex X.O).CommShift₂Int :=
      Functor.map₂HomologicalComplexReg_commShift₂Int _
    NatTrans.CommShift₂Int (toTensorCurried X) :=
  letI := derivedTensorBifunctorLifting X
  Localization.commShift₂Int_of_lifting₂ (kFlatComplexes X).ι DerivedCategory.Q
    DerivedCategory.Q (kFlatComplexQuasiIso X)
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    (Stacks.SheafOfModules.Tensor.tensorComplex X.O ⋙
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

end Stacks.SheafOfModules

end
