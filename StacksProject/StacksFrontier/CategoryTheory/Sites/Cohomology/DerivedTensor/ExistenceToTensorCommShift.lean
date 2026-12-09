module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ExistenceFreeSections
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ExistenceOnARingedSite
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ToTensorCommShiftTwo
public import StacksFrontier.Homology.KFlat.BifunctorToTensorCommShift

/-!
# The constructed derived tensor products commute with the shifts through `toTensor`

The two constructions of a derived tensor product datum on a ringed site of Stacks 06YU take
the bifunctor `CochainComplex.KFlatBifunctor.derivedBifunctor` of `⊗_O`, with its shift
structure descended from that of the total complex, and the canonical map
`CochainComplex.KFlatBifunctor.toTensor`:
`Stacks.DerivedTensor.RingedSite.derivedTensorProductConstruction` over the structure sheaf of
a small site, and `Stacks.SheafOfModules.FreeSections.derivedTensorProduct` over a ringed site
with independent universes.  This file proves for both the condition
`DerivedTensorProduct.ToTensorCommShift₂`: the canonical map
`Q K ⊗^L Q L ⟶ Q Tot(K ⊗_O L)` commutes with the shifts in each variable, those of `tensor` on
the source and Mathlib's commutation of the total complex with the shifts, with its signs, on
the target.

## Main results

* `Stacks.DerivedTensor.RingedSite.derivedTensorProductConstruction_toTensorCommShift₂` and
  `Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct_toTensorCommShift₂`: **the
  derived tensor product over the structure sheaf of a small site satisfies the shift
  condition.**
* `Stacks.SheafOfModules.FreeSections.derivedTensorProduct_toTensorCommShift₂`: **the derived
  tensor product of a ringed site with independent universes satisfies the shift condition.**

## Implementation notes

The two fields of `CategoryTheory.NatTrans.CommShift₂Int` are, up to the unfolding of the
definitions, `CochainComplex.KFlatBifunctor.toTensorSecond_commShift` and
`toTensorFirst_commShift` at `⊗_O`: the target's shift structure is Mathlib's
`CategoryTheory.Functor.map₂CochainComplex`, read at the copy
`CategoryTheory.Functor.map₂HomologicalComplexReg` that `Stacks.SheafOfModules.Tensor.tensorComplex`
unfolds to.  The resolutions those theorems take are the K-flat resolutions of Stacks 06YS
that the constructions use, and left K-flat ones, which a K-flat resolution is by the symmetry
of `⊗_O`.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex.KFlatBifunctor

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
    (derivedTensorProductConstruction R).ToTensorCommShift₂ := by
  let := (derivedTensorProductConstruction R).commShift₂
  let : (Stacks.SheafOfModules.Tensor.tensorComplex R).CommShift₂Int :=
    Functor.map₂HomologicalComplexReg_commShift₂Int _
  exact
    { commShift_app := fun K ↦
        toTensorSecond_commShift _ (exists_kFlat_quasiIso R) (exists_kFlatLeft_quasiIso R) K
      commShift_flipApp := fun L ↦
        toTensorFirst_commShift _ (exists_kFlat_quasiIso R) (exists_kFlatLeft_quasiIso R) L }

/-- **The canonical derived tensor product over the structure sheaf of a small site satisfies the
shift condition.** -/
theorem canonicalDerivedTensorProduct_toTensorCommShift₂ :
    (canonicalDerivedTensorProduct R).ToTensorCommShift₂ := by
  rw [canonicalDerivedTensorProduct_eq]
  exact derivedTensorProductConstruction_toTensorCommShift₂ R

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

/-- Every complex of `O`-modules receives a quasi-isomorphism from a left K-flat complex: a
K-flat resolution (Stacks 06YS, `existsKFlatRes`), which is left K-flat by the symmetry of
`⊗_O`. -/
theorem existsKFlatLeftRes :
    ∀ G : CochainComplex (AlgebraicGeometry.RingedSite.Modules.{c, v, w} X) ℤ,
      ∃ (P : CochainComplex (AlgebraicGeometry.RingedSite.Modules.{c, v, w} X) ℤ) (p : P ⟶ G),
        KFlatLeft (Stacks.SheafOfModules.Tensor.sheafTensor.{c, v, w, w, w} X.O) P ∧
          QuasiIso p := fun G ↦ by
  obtain ⟨P, p, hP, hp⟩ := existsKFlatRes X G
  exact ⟨P, p, Stacks.DerivedTensor.RingedSite.kFlatLeft_of_kFlat X.O hP, hp⟩

variable [HasDerivedCategory.{d} (AlgebraicGeometry.RingedSite.Modules.{c, v, w} X)]

/-- **The derived tensor product of a ringed site with independent universes satisfies the
shift condition**: its canonical map `Q K ⊗^L Q L ⟶ Q Tot(K ⊗_O L)` commutes with the shifts in
each variable. -/
theorem derivedTensorProduct_toTensorCommShift₂ :
    (derivedTensorProduct X).ToTensorCommShift₂ := by
  let := (derivedTensorProduct X).commShift₂
  let : (Stacks.SheafOfModules.Tensor.tensorComplex X.O).CommShift₂Int :=
    Functor.map₂HomologicalComplexReg_commShift₂Int _
  exact
    { commShift_app := fun K ↦
        toTensorSecond_commShift _ (existsKFlatRes X) (existsKFlatLeftRes X) K
      commShift_flipApp := fun L ↦
        toTensorFirst_commShift _ (existsKFlatRes X) (existsKFlatLeftRes X) L }

end Stacks.SheafOfModules.FreeSections

end
