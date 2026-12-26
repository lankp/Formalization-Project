/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ExistenceFreeSections
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ExistenceOnARingedSite
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ToTensorCommShiftTwo

/-!
# The constructed derived tensor products commute with the shifts through `toTensor`

Two of the constructions of a derived tensor product datum on a ringed site of Stacks 06YU take
the bifunctor `CochainComplex.KFlatBifunctor.derivedBifunctor` of `⊗_O`, with its shift
structure descended from that of the total complex, and the canonical map
`CochainComplex.KFlatBifunctor.toTensor`:
`Stacks.DerivedTensor.RingedSite.derivedTensorProductConstruction` over the structure sheaf of
a small site, and `Stacks.SheafOfModules.FreeSections.derivedTensorProduct` over a ringed site
with independent universes.  Both satisfy the condition `DerivedTensorProduct.ToTensorCommShift₂`
(the canonical map `Q K ⊗^L Q L ⟶ Q Tot(K ⊗_O L)` commutes with the shifts in each variable), as
every datum does by its field `toTensor_commShift₂`; the constructions fill that field with
`CochainComplex.KFlatBifunctor.toTensorSecond_commShift` and `toTensorFirst_commShift`.

## Main results

* `Stacks.DerivedTensor.RingedSite.derivedTensorProductConstruction_toTensorCommShift₂` and
  `Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct_toTensorCommShift₂`: **the
  derived tensor product over the structure sheaf of a small site satisfies the shift
  condition.**
* `Stacks.SheafOfModules.FreeSections.derivedTensorProduct_toTensorCommShift₂`: **the derived
  tensor product of a ringed site with independent universes satisfies the shift condition.**

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory

/-! ### Over the structure sheaf of a small site -/

namespace Stacks.DerivedTensor.RingedSite

universe u d

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (Modules R)]
  [(Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u} R).Additive]
  [∀ M, ((Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u} R).obj M).Additive]
  [∀ (K L : CochainComplex (Modules R) ℤ),
    HomologicalComplex.HasMapBifunctor K L (Stacks.SheafOfModules.Tensor.sheafTensor R)
      (ComplexShape.up ℤ)]

/-- **The construction of the derived tensor product over the structure sheaf of a small site
satisfies the shift condition**: its canonical map `Q K ⊗^L Q L ⟶ Q Tot(K ⊗_R L)` commutes with
the shifts in each variable. -/
theorem derivedTensorProductConstruction_toTensorCommShift₂ :
    (derivedTensorProductConstruction R).ToTensorCommShift₂ :=
  (derivedTensorProductConstruction R).toTensorCommShift₂

/-- **The canonical derived tensor product over the structure sheaf of a small site satisfies the
shift condition.** -/
theorem canonicalDerivedTensorProduct_toTensorCommShift₂ :
    (canonicalDerivedTensorProduct R).ToTensorCommShift₂ :=
  (canonicalDerivedTensorProduct R).toTensorCommShift₂

end Stacks.DerivedTensor.RingedSite

/-! ### Over a ringed site with independent universes -/

namespace Stacks.SheafOfModules.FreeSections

universe c v w d

attribute [local instance] Stacks.hasSheafCompose_forget₂_commRingCat

variable (X : AlgebraicGeometry.RingedSite.{c, v, w})
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(Stacks.SheafOfModules.Tensor.sheafTensor.{c, v, w, w, w} X.O).Additive]
  [∀ M, ((Stacks.SheafOfModules.Tensor.sheafTensor.{c, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (AlgebraicGeometry.RingedSite.Modules.{c, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (Stacks.SheafOfModules.Tensor.sheafTensor X.O) (ComplexShape.up ℤ)]

variable [HasDerivedCategory.{d} (AlgebraicGeometry.RingedSite.Modules.{c, v, w} X)]

/-- **The derived tensor product of a ringed site with independent universes satisfies the
shift condition**: its canonical map `Q K ⊗^L Q L ⟶ Q Tot(K ⊗_O L)` commutes with the shifts in
each variable. -/
theorem derivedTensorProduct_toTensorCommShift₂ :
    (derivedTensorProduct X).ToTensorCommShift₂ :=
  (derivedTensorProduct X).toTensorCommShift₂

end Stacks.SheafOfModules.FreeSections

end
