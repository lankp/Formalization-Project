/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.PullbackTensorComparisonCommShift

/-!
# The pullback of a derived tensor product and the shifts of the second factor

AxiomMath proves that the isomorphism $\mathbf Lf^*(K \otimes^{\mathbf L} L) \cong
\mathbf Lf^*K \otimes^{\mathbf L} \mathbf Lf^*L$ (Stacks 079U) commutes with the shifts of `K`
(`derivedPullbackTensorIso_bifunctorComparisonFlip_commShift`).  This file proves the same for the
shifts of `L`.

## Main results

* `Stacks.Cohomology.DerivedPullbackTensor.commShift_derivedPullbackTensorIsoRight`.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

open scoped CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] {T : C ⥤ C ⥤ C} {T' : D ⥤ D ⥤ D} {F : C ⥤ D}
  (δ : uncurry.obj T ⋙ F ⟶ F.prod F ⋙ uncurry.obj T')

/-- A comparison `F (T (K, L)) ⟶ T' (F K, F L)` of bifunctors at a fixed first argument `K`, as a
morphism of functors of the second. -/
@[simps]
def bifunctorComparisonRight (K : C) : T.obj K ⋙ F ⟶ F ⋙ T'.obj (F.obj K) where
  app L := δ.app (K, L)
  naturality {L L'} v := by simpa using δ.naturality (𝟙 K ×ₘ v)

/-- The components of a comparison of bifunctors at isomorphic first arguments commute with the
shifts at the same time. -/
private lemma commShift_bifunctorComparisonRight_of_iso {A : Type*} [AddMonoid A] [HasShift C A]
    [HasShift D A] [F.CommShift A] [∀ K, (T.obj K).CommShift A] [∀ K, (T'.obj K).CommShift A]
    [∀ {K K' : C} (g : K ⟶ K'), NatTrans.CommShift (T.map g) A]
    [∀ {K K' : D} (g : K ⟶ K'), NatTrans.CommShift (T'.map g) A] {K K' : C} (e : K ≅ K')
    [NatTrans.CommShift (bifunctorComparisonRight δ K') A] :
    NatTrans.CommShift (bifunctorComparisonRight δ K) A := by
  have : NatTrans.CommShift (isoWhiskerRight (T.mapIso e) F).hom A :=
    inferInstanceAs (NatTrans.CommShift (whiskerRight (T.map e.hom) F) A)
  have : NatTrans.CommShift (isoWhiskerLeft F (T'.mapIso (F.mapIso e))).hom A :=
    inferInstanceAs (NatTrans.CommShift (whiskerLeft F (T'.map (F.map e.hom))) A)
  refine NatTrans.commShift_of_eq_conj (isoWhiskerRight (T.mapIso e) F)
    (isoWhiskerLeft F (T'.mapIso (F.mapIso e))) (bifunctorComparisonRight δ K') ?_
  rw [← Category.assoc, Iso.eq_comp_inv]
  ext L
  simpa using (δ.naturality (e.hom ×ₘ 𝟙 L)).symm

end CategoryTheory.Functor

namespace Stacks.Cohomology.DerivedPullbackTensor

universe u

attribute [local instance] HasDerivedCategory.standard

open AlgebraicGeometry.RingedSpace.KFlatDerivedPullback (Modules)

attribute [local implicit_reducible] structureSheafRing
  StacksDraft.KFlat.modulePullback TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf Stacks.SheafOfModules.Tensor.ringSheaf

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The comparison at a first argument in the image of `kFlatQY`, restricted along `kFlatQY` in the
second, is the second-variable component of `modelsComparison`, up to isomorphisms with identity
components. -/
private lemma whiskerLeft_bifunctorComparisonRight_eq (M₁ :
    (CochainComplex.KFlatBifunctor.kFlatObjects
      (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory) :
    Functor.whiskerLeft (kFlatQY (Y := Y))
        (Functor.bifunctorComparisonRight (derivedPullbackTensorIso f).hom
          ((kFlatQY (Y := Y)).obj M₁)) =
      ((curryModelsPullbackOfTensorIso f).app M₁).hom ≫
        (Functor.curry.map (modelsComparison f).hom).app M₁ ≫
          ((curryModelsTensorOfPullbacksIso f).app M₁).inv := by
  ext M₂
  change (derivedPullbackTensorIso f).hom.app ((kFlatQY (Y := Y)).obj M₁,
    (kFlatQY (Y := Y)).obj M₂) = _
  rw [derivedPullbackTensorIso_hom_app_kFlatQY]
  exact eq_id_comp_comp_id _

private lemma commShift_whiskerLeft_bifunctorComparisonRight (M₁ :
    (CochainComplex.KFlatBifunctor.kFlatObjects
      (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory) :
    letI := curriedModelsPullbackOfTensor_commShift₂Int f
    letI := curriedModelsTensorOfPullbacks_commShift₂Int f
    NatTrans.CommShift (show (curriedModelsPullbackOfTensor f).obj M₁ ⟶
      (curriedModelsTensorOfPullbacks f).obj M₁ from
        Functor.whiskerLeft (kFlatQY (Y := Y))
          (Functor.bifunctorComparisonRight (derivedPullbackTensorIso f).hom
            ((kFlatQY (Y := Y)).obj M₁))) ℤ := by
  let := curriedModelsPullbackOfTensor_commShift₂Int f
  let := curriedModelsTensorOfPullbacks_commShift₂Int f
  let := curryModelsPullbackOfTensor_commShift₂Int f
  let := curryModelsTensorOfPullbacks_commShift₂Int f
  have hθ := (modelsComparisonCommShift₂ f).commShift_app M₁
  have := Functor.CommShift.ofIso_compatibility ((curryModelsPullbackOfTensorIso f).app M₁) ℤ
  have := Functor.CommShift.ofIso_compatibility ((curryModelsTensorOfPullbacksIso f).app M₁) ℤ
  exact NatTrans.commShift_of_eq_conj ((curryModelsPullbackOfTensorIso f).app M₁)
    ((curryModelsTensorOfPullbacksIso f).app M₁)
    ((Functor.curry.map (modelsComparison f).hom).app M₁)
    (whiskerLeft_bifunctorComparisonRight_eq f M₁)

private lemma commShift_bifunctorComparisonRight_kFlatQY (M₁ :
    (CochainComplex.KFlatBifunctor.kFlatObjects
      (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory) :
    letI := Stacks.Cohomology.KFlatDerivedPullback.derivedPullback_commShift f
    letI := derivedTensorCommShift₂Int Y
    letI := derivedTensorCommShift₂Int X
    NatTrans.CommShift (Functor.bifunctorComparisonRight (derivedPullbackTensorIso f).hom
      ((kFlatQY (Y := Y)).obj M₁)) ℤ := by
  let := Stacks.Cohomology.KFlatDerivedPullback.derivedPullback_commShift f
  let := derivedTensorCommShift₂Int Y
  let := derivedTensorCommShift₂Int X
  let := derivedPullbackAdditive f
  exact NatTrans.commShift_of_whiskerLeft (kFlatQY (Y := Y)) _
    (NatTrans.commShift_of_eq_data rfl rfl _
      (commShift_whiskerLeft_bifunctorComparisonRight f M₁))

/-- **Stacks 079U**: the isomorphism $\mathbf Lf^*(K \otimes^{\mathbf L} L) \cong
\mathbf Lf^*K \otimes^{\mathbf L} \mathbf Lf^*L$ commutes with the shifts of `L`, for every `K`. -/
theorem commShift_derivedPullbackTensorIsoRight (K : DerivedCategory (Modules Y)) :
    letI := Stacks.Cohomology.KFlatDerivedPullback.derivedPullback_commShift f
    letI := derivedTensorCommShift₂Int Y
    letI := derivedTensorCommShift₂Int X
    NatTrans.CommShift
      (Functor.bifunctorComparisonRight (derivedPullbackTensorIso f).hom K) ℤ := by
  let := Stacks.Cohomology.KFlatDerivedPullback.derivedPullback_commShift f
  let := derivedTensorCommShift₂Int Y
  let := derivedTensorCommShift₂Int X
  have := commShift_bifunctorComparisonRight_kFlatQY f ((kFlatQY (Y := Y)).objPreimage K)
  exact Functor.commShift_bifunctorComparisonRight_of_iso _
    ((kFlatQY (Y := Y)).objObjPreimageIso K).symm

end Stacks.Cohomology.DerivedPullbackTensor
