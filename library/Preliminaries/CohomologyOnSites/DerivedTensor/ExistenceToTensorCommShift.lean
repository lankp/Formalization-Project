/-
Added to AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316, by Pat Lank:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ExistenceToTensorCommShift.lean
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceFreeSections
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.ToTensorCommShiftTwo

/-!
# The constructed derived tensor products commute with the shifts through `toTensor`

Two of the constructions of a derived tensor product datum on a ringed site of Stacks 06YU take
the bifunctor `CochainComplex.KFlatBifunctor.derivedBifunctor` of `⊗_O`, with its shift
structure descended from that of the total complex, and the canonical map
`CochainComplex.KFlatBifunctor.toTensor`:
`DCAG.DerivedTensor.RingedSite.derivedTensorProductConstruction` over the structure sheaf of
a small site, and `DCAG.SheafOfModules.FreeSections.derivedTensorProduct` over a ringed site
with independent universes.  Both satisfy the condition `DerivedTensorProduct.ToTensorCommShift₂`
(the canonical map `Q K ⊗^L Q L ⟶ Q Tot(K ⊗_O L)` commutes with the shifts in each variable), as
every datum does by its field `toTensor_commShift₂`; the constructions fill that field with
`CochainComplex.KFlatBifunctor.toTensorSecond_commShift` and `toTensorFirst_commShift`.

## Main results

* `DCAG.DerivedTensor.RingedSite.derivedTensorProductConstruction_toTensorCommShift₂` and
  `DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct_toTensorCommShift₂`: **the
  derived tensor product over the structure sheaf of a small site satisfies the shift
  condition.**
* `DCAG.SheafOfModules.FreeSections.derivedTensorProduct_toTensorCommShift₂`: **the derived
  tensor product of a ringed site with independent universes satisfies the shift condition.**

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory

/-! ### Over the structure sheaf of a small site -/

namespace DCAG.DerivedTensor.RingedSite

universe u d

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (Modules R)]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u} R).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u} R).obj M).Additive]
  [∀ (K L : CochainComplex (Modules R) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor R)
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

end DCAG.DerivedTensor.RingedSite

/-! ### Over a ringed site with independent universes -/

namespace DCAG.SheafOfModules.FreeSections

universe c v w d

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable (X : AlgebraicGeometry.RingedSite.{c, v, w})
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{c, v, w, w, w} X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{c, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (AlgebraicGeometry.RingedSite.Modules.{c, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor X.O) (ComplexShape.up ℤ)]

variable [HasDerivedCategory.{d} (AlgebraicGeometry.RingedSite.Modules.{c, v, w} X)]

/-- **The derived tensor product of a ringed site with independent universes satisfies the
shift condition**: its canonical map `Q K ⊗^L Q L ⟶ Q Tot(K ⊗_O L)` commutes with the shifts in
each variable. -/
theorem derivedTensorProduct_toTensorCommShift₂ :
    (derivedTensorProduct X).ToTensorCommShift₂ :=
  (derivedTensorProduct X).toTensorCommShift₂

end DCAG.SheafOfModules.FreeSections

end
