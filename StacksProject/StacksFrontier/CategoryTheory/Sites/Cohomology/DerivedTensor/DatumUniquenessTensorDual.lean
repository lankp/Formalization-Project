/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.DatumUniqueness
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedTensorDual

/-!
# The canonical map of Stacks 08JD does not depend on the derived tensor product datum

Let `X` be a ringed site whose objects, morphisms and sections all live in one universe `u`
(`RingedSite.{u, u, u}`), with its standard derived category `D(O)`, and let `T`, `T'` be two
derived tensor product data on `D(O)`. The
isomorphism `Stacks.SheafOfModules.DerivedTensorProduct.tensorIso` between their bifunctors, the
unique one carrying the canonical map of `T` to that of `T'`, carries the derived composition
morphism of Stacks 0A98 built from `T` to the one built from `T'`, and hence the canonical map
`M ⊗^L_O L^∨ ⟶ RSheafHom(L, M)` of Stacks 08JD built from `T` to the one built from `T'`.

## Main results

* `AlgebraicGeometry.RingedSite.tensorIso_hom_app_app_comp_derivedTensorMap`: the comparison
  commutes with the morphisms of derived tensor products induced by morphisms of the factors.
* `AlgebraicGeometry.RingedSite.tensorIso_hom_app_app_comp_derivedSheafHomComposition`: the
  transport of derived composition (Stacks 0A98).
* `AlgebraicGeometry.RingedSite.tensorIso_hom_app_app_comp_derivedTensorDualToSheafHom`: the
  transport of the canonical map of Stacks 08JD.

## References

* [Stacks Project, Tag 08JD](https://stacks.math.columbia.edu/tag/08JD)
* [Stacks Project, Tag 0A98](https://stacks.math.columbia.edu/tag/0A98)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.SheafOfModules.DerivedTensorProduct
  (tensorIso tensorIso_hom_app_app_comp_toTensor_assoc)

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u}
      (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Stacks.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]
  (T T' : Stacks.SheafOfModules.DerivedTensorProduct X)

/-- The comparison of two data commutes with the morphisms of derived tensor products induced by
morphisms in both factors. -/
@[reassoc]
theorem tensorIso_hom_app_app_comp_derivedTensorMap
    {A A' B B' : DerivedCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))}
    (a : A ⟶ A') (b : B ⟶ B') :
    ((tensorIso T T').hom.app A).app B ≫ derivedTensorMap X T' a b =
      derivedTensorMap X T a b ≫ ((tensorIso T T').hom.app A').app B' := by
  simp only [derivedTensorMap, Category.assoc]
  rw [← NatTrans.naturality_app_assoc, NatTrans.naturality]

/-- **Derived composition of Stacks 0A98 does not depend on the datum**: the comparison of two
data carries the composition morphism `RSheafHom(L, M) ⊗^L RSheafHom(K, L) ⟶ RSheafHom(K, M)`
built from the first to the one built from the second. -/
theorem tensorIso_hom_app_app_comp_derivedSheafHomComposition (Hd : DerivedInternalHom X)
    (K L M : DerivedCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))) :
    ((tensorIso T T').hom.app ((Hd.hom.obj (op L)).obj M)).app ((Hd.hom.obj (op K)).obj L) ≫
        derivedSheafHomComposition X T' Hd K L M =
      derivedSheafHomComposition X T Hd K L M := by
  simp only [derivedSheafHomComposition, derivedCompositionOnKInjectiveModel,
    homComplexDerivedComposition, Category.assoc]
  rw [tensorIso_hom_app_app_comp_derivedTensorMap_assoc,
    tensorIso_hom_app_app_comp_derivedTensorMap_assoc, tensorIso_hom_app_app_comp_toTensor_assoc]

/-- **The canonical map of Stacks 08JD does not depend on the datum**: the comparison of two data
carries the map `M ⊗^L_O L^∨ ⟶ RSheafHom(L, M)` built from the first to the one built from the
second. -/
theorem tensorIso_hom_app_app_comp_derivedTensorDualToSheafHom
    (L M : DerivedCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))) :
    ((tensorIso T T').hom.app M).app (derivedDual X L) ≫ derivedTensorDualToSheafHom X T' L M =
      derivedTensorDualToSheafHom X T L M := by
  have h := tensorIso_hom_app_app_comp_derivedSheafHomComposition X T T'
    (derivedInternalHomOfBifunctor X) L (derivedStructureSheaf X) M
  simp only [derivedTensorDualToSheafHom]
  rw [← NatTrans.naturality_app_assoc]
  exact congrArg ((T.tensor.map (derivedStructureSheafHomIso X M).inv).app (derivedDual X L) ≫ ·) h

end AlgebraicGeometry.RingedSite
