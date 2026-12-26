/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.AssociativityGeneral
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.DatumUniqueness
public import StacksFrontier.CategoryTheory.Monoidal.ReseatComparison

/-!
# The constraints of Stacks 0FPT do not depend on the derived tensor product datum

Let `(C, O)` be a ringed site whose objects live in a universe `c` and whose morphisms and
sections live in the universe `u` of the sheaf of rings, and let `T`, `T'` be two derived tensor
product data on `D(O)` (Stacks 06YU). The isomorphism
`Stacks.SheafOfModules.DerivedTensorProduct.tensorIso` between their bifunctors, the unique one
carrying the canonical map of `T` to that of `T'`, carries the constraints of Stacks 0FPT built
from `T` to those built from `T'`: the associator, the left unit constraint of the monoidal
structure re-seated onto the datum, and the unit isomorphism `E ⊗^L O[0] ≅ E`.

## Main results

* `CategoryTheory.MonoidalCategory.reseatComparison_leftUnitor`: in a bare monoidal category,
  the comparison of two re-seatings of one monoidal structure with the same unit carries the
  left unitor of the first to that of the second (the companion of
  `CategoryTheory.MonoidalCategory.reseatComparison_associator`).
* `Stacks.SheafOfModules.DerivedTensorProduct.tensorIso_eq_monoidalTensorIso`: the comparison of
  two data is the comparison through the monoidal structure of Stacks 0FPT.
* `Stacks.SheafOfModules.DerivedTensorProduct.tensorIso_hom_app_app_comp_associatorGeneral`,
  `tensorIso_hom_app_comp_leftUnitor`, `tensorIso_hom_app_app_comp_unitIso`: the transport of the
  associator, of the left unitor and of the unit isomorphism.

## Implementation notes

`reseatComparison_leftUnitor` belongs beside `reseatComparison_associator` in
`StacksFrontier.CategoryTheory.Monoidal.ReseatComparison`; it is stated here so as not to change
that module, which sits low in the import graph.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] {T₁ T₂ : C ⥤ C ⥤ C} {U : C}

/-- **The comparison of two re-seatings of one monoidal structure with the same unit carries the
left unitor of the first to that of the second.** -/
theorem reseatComparison_leftUnitor (e₁ : curriedTensor C ≅ T₁) (e₂ : curriedTensor C ≅ T₂)
    (ε : 𝟙_ C ≅ U) (X : C) :
    reseatComparison e₁ e₂ U X ≫
        (@leftUnitor C _ (reseat e₂ ε).toMonoidalCategoryStruct X).hom =
      (@leftUnitor C _ (reseat e₁ ε).toMonoidalCategoryStruct X).hom := by
  rw [reseat_leftUnitor, reseat_leftUnitor]
  simp

end CategoryTheory.MonoidalCategory

namespace Stacks.SheafOfModules.DerivedTensorProduct

open AlgebraicGeometry

universe c u d

variable {X : AlgebraicGeometry.RingedSite.{c, u, u}}
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{c, u, u} X)]

attribute [local instance] DerivedMonoidalGeneral.derivedMonoidal

/-- **The comparison of two data is the comparison through the monoidal structure of
Stacks 0FPT**: both bifunctors are compared with the tensor product of
`Stacks.SheafOfModules.DerivedMonoidalGeneral.derivedMonoidal` by `monoidalTensorIso`. -/
theorem tensorIso_eq_monoidalTensorIso (T T' : DerivedTensorProduct.{c, u, u, d} X) :
    tensorIso T T' = T.monoidalTensorIso.symm ≪≫ T'.monoidalTensorIso := by
  ext1
  refine Localization.natTrans₂_ext (DerivedMonoidalGeneral.kFlatComplexQ X.O)
    (DerivedMonoidalGeneral.kFlatComplexQ X.O) (DerivedMonoidalGeneral.kFlatComplexQuasiIso X.O)
    (DerivedMonoidalGeneral.kFlatComplexQuasiIso X.O) fun A B ↦ ?_
  have hA : IsKFlat X.O A.1 := A.2
  have hB : IsKFlat X.O B.1 := B.2
  change ((tensorIso T T').hom.app (DerivedCategory.Q.obj A.1)).app (DerivedCategory.Q.obj B.1) =
    (T.monoidalTensorIso.inv.app (DerivedCategory.Q.obj A.1)).app (DerivedCategory.Q.obj B.1) ≫
      (T'.monoidalTensorIso.hom.app (DerivedCategory.Q.obj A.1)).app (DerivedCategory.Q.obj B.1)
  rw [← cancel_epi ((T.monoidalTensorIso.hom.app (DerivedCategory.Q.obj A.1)).app
      (DerivedCategory.Q.obj B.1)), Iso.hom_inv_id_app_app_assoc,
    tensorIso_hom_app_app T T' A.1 B.1 hA hB, T.monoidalTensorIso_hom_app_app A.1 B.1 hA hB,
    T'.monoidalTensorIso_hom_app_app A.1 B.1 hA hB]
  exact (Category.assoc _ _ _).trans
    (congrArg ((DerivedMonoidalGeneral.kFlatComparison X.O hA hB).hom ≫ ·)
      (Iso.inv_hom_id_assoc _ _))

/-- **The associator of Stacks 0FPT does not depend on the datum**: the comparison of two data
carries the associator `(K ⊗^L L) ⊗^L M ≅ K ⊗^L (L ⊗^L M)` built from the first to the one built
from the second. -/
theorem tensorIso_hom_app_app_comp_associatorGeneral (T T' : DerivedTensorProduct.{c, u, u, d} X)
    (K L M : RingedSite.DerivedModules.{c, u, u, d} X) :
    ((tensorIso T T').hom.app ((T.tensor.obj K).obj L)).app M ≫
        (T'.tensor.map (((tensorIso T T').hom.app K).app L)).app M ≫
        (T'.associatorGeneral K L M).hom =
      (T.associatorGeneral K L M).hom ≫
        ((tensorIso T T').hom.app K).app ((T.tensor.obj L).obj M) ≫
        (T'.tensor.obj K).map (((tensorIso T T').hom.app L).app M) := by
  rw [tensorIso_eq_monoidalTensorIso]
  exact reseatComparison_associator T.monoidalTensorIso T'.monoidalTensorIso _ _ K L M

/-- **The left unit constraint of Stacks 0FPT does not depend on the datum**: the comparison of
two data carries the left unitor `O[0] ⊗^L K ≅ K` built from the first to the one built from the
second. -/
theorem tensorIso_hom_app_comp_leftUnitor (T T' : DerivedTensorProduct.{c, u, u, d} X) :
    (tensorIso T T').hom.app ((DerivedCategory.singleFunctor (RingedSite.Modules.{c, u, u} X) 0).obj
        (_root_.SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf.{c, u, u} X.O))) ≫
        T'.leftUnitor.hom =
      T.leftUnitor.hom := by
  ext K
  rw [NatTrans.comp_app, tensorIso_eq_monoidalTensorIso]
  exact reseatComparison_leftUnitor T.monoidalTensorIso T'.monoidalTensorIso _ K

/-- **The unit isomorphism `E ⊗^L O[0] ≅ E` does not depend on the datum**: the comparison of two
data carries the one of the first to the one of the second. -/
theorem tensorIso_hom_app_app_comp_unitIso (T T' : DerivedTensorProduct.{c, u, u, d} X)
    (E : RingedSite.DerivedModules.{c, u, u, d} X) :
    ((tensorIso T T').hom.app E).app
        ((DerivedCategory.singleFunctor (RingedSite.Modules.{c, u, u} X) 0).obj
          (_root_.SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf.{c, u, u} X.O))) ≫
        (T'.unitIso E).hom =
      (T.unitIso E).hom := by
  change ((tensorIso T T').hom.app E).app (DerivedCategory.Q.obj
      ((HomologicalComplex.single (RingedSite.Modules.{c, u, u} X) (ComplexShape.up ℤ) 0).obj
        (_root_.SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf.{c, u, u} X.O)))) ≫
      (T'.unitIso E).hom = (T.unitIso E).hom
  simp only [unitIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_inv]
  rw [← NatTrans.naturality_app_assoc, ← T.toTensor_eq_comparisonRight,
    ← T'.toTensor_eq_comparisonRight, tensorIso_hom_app_app_comp_toTensor_assoc]

end Stacks.SheafOfModules.DerivedTensorProduct
