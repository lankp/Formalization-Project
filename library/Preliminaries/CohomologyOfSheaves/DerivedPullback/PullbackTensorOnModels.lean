/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorOnModels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison

/-!
# The isomorphism of derived pullback and tensor product at K-flat complexes

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The isomorphism
`Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` was constructed from the one for K-flat complexes. At K-flat
complexes it is the latter.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso_hom_app_kFlatQPair`: the statement
  for K-flat objects of the homotopy category.
* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso_hom_app_of_kFlat`: the statement
  for K-flat complexes.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

/-- A composite `p ≫ q ≫ e⁻¹ ≫ e` is `p ≫ q`. -/
private lemma comp_inv_hom_cancel {C : Type*} [Category C] {W Z₁ Z₂ Z₃ : C}
    (p : W ⟶ Z₁) (q : Z₁ ⟶ Z₂) (e : Z₃ ≅ Z₂) : (p ≫ q ≫ e.inv) ≫ e.hom = p ≫ q := by
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

attribute [local instance] HasDerivedCategory.standard

variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] kFlatQPair_isLocalization

/-- At a pair of K-flat objects of the homotopy category, the isomorphism `derivedPullbackTensorIso`
is `modelsComparison`. -/
theorem derivedPullbackTensorIso_hom_app_kFlatQPair
    (M : (CochainComplex.KFlatBifunctor.kFlatObjects
          (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)).FullSubcategory ×
        (CochainComplex.KFlatBifunctor.kFlatObjects
          (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)).FullSubcategory) :
    (derivedPullbackTensorIso f).hom.app ((kFlatQPair (Y := Y)).obj M) =
      (modelsComparison f).hom.app M := by
  dsimp only [derivedPullbackTensorIso]
  rw [Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  simp

/-- A pair of K-flat cochain complexes, read as a pair of K-flat objects of the homotopy
category.  Kept reducible so that the two projections back to `K` and `L` reduce. -/
private abbrev kFlatPairOf
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L) :
    (CochainComplex.KFlatBifunctor.kFlatObjects
        (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)).FullSubcategory ×
      (CochainComplex.KFlatBifunctor.kFlatObjects
        (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)).FullSubcategory :=
  (⟨(HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K, hK⟩,
    ⟨(HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj L, hL⟩)

/-- At K-flat complexes `K` and `L` of `O_Y`-modules, the isomorphism `derivedPullbackTensorIso` is
`modelComparison`. -/
theorem derivedPullbackTensorIso_hom_app_of_kFlat
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L) :
    (derivedPullbackTensorIso f).hom.app
        (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) =
      (modelComparison f K L hK hL).hom := by
  have h := (derivedPullbackTensorIso f).hom.naturality
    (kFlatQPairIso (kFlatPairOf K L hK hL)).hom
  rw [derivedPullbackTensorIso_hom_app_kFlatQPair f (kFlatPairOf K L hK hL)] at h
  have key : (modelsComparison f).hom.app (kFlatPairOf K L hK hL) =
      ((pullbackOfTensor f).mapIso (kFlatQPairIso (kFlatPairOf K L hK hL))).hom ≫
        (modelComparison f K L hK hL).hom ≫
          ((tensorOfPullbacks f).mapIso (kFlatQPairIso (kFlatPairOf K L hK hL))).inv := rfl
  have h' : ((pullbackOfTensor f).mapIso (kFlatQPairIso (kFlatPairOf K L hK hL))).hom ≫
        (derivedPullbackTensorIso f).hom.app
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) =
      (modelsComparison f).hom.app (kFlatPairOf K L hK hL) ≫
        ((tensorOfPullbacks f).mapIso (kFlatQPairIso (kFlatPairOf K L hK hL))).hom := h
  refine (Iso.cancel_iso_hom_left
    ((pullbackOfTensor f).mapIso (kFlatQPairIso (kFlatPairOf K L hK hL))) _ _).1 ?_
  rw [h', key]
  exact comp_inv_hom_cancel _ _ _

end DCAG.Cohomology.DerivedPullbackTensor

end
