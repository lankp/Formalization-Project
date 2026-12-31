/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorComparisonCommShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Functor.TransportBifunctorComparisonCommShift
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftModels

/-!
# The isomorphism of derived pullback and tensor product commutes with the shift

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. For each `L` in `D(O_Y)`, the
isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L`, natural in `K`, commutes with the shift.

## Main results

* `derivedPullbackTensorIso_bifunctorComparisonFlip_commShift`:
  the statement.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

attribute [local instance] HasDerivedCategory.standard

open AlgebraicGeometry.RingedSpace.KFlatDerivedPullback (Modules)

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.Tensor.ringSheaf

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The localization of the K-flat objects of the homotopy category is essentially surjective. -/
instance kFlatQY_essSurj : (kFlatQY (Y := Y)).EssSurj :=
  Localization.essSurj _ (CochainComplex.KFlatBifunctor.kFlatQuasiIso
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf))

/-- A morphism against itself wrapped in identities. -/
theorem eq_id_comp_comp_id {C : Type*} [Category C] {A B : C} (a : A ⟶ B) :
    a = 𝟙 A ≫ a ≫ 𝟙 B := by
  simp

attribute [local instance] kFlatQPair_isLocalization in
/-- At a pair of K-flat complexes the comparison `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` is
`modelsComparison`. -/
theorem derivedPullbackTensorIso_hom_app_kFlatQY (M₁ M₂ :
    (CochainComplex.KFlatBifunctor.kFlatObjects
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory) :
    (derivedPullbackTensorIso f).hom.app ((kFlatQY (Y := Y)).obj M₁, (kFlatQY (Y := Y)).obj M₂) =
      (modelsComparison f).hom.app (M₁, M₂) := by
  change (Localization.liftNatTrans (kFlatQPair (Y := Y)) (kFlatQuasiIsoPair (Y := Y)) _ _
    (pullbackOfTensor f) (tensorOfPullbacks f) (modelsComparison f).hom).app
      ((kFlatQPair (Y := Y)).obj (M₁, M₂)) = _
  rw [Localization.liftNatTrans_app]
  exact (eq_id_comp_comp_id _).symm

/-- Let `L` be K-flat. On K-flat objects `K`, the isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L`,
natural in `K`, is `modelsComparison` in the first variable, under the isomorphisms of curried
forms. -/
theorem whiskerLeft_bifunctorComparisonFlip_eq (M₂ :
    (CochainComplex.KFlatBifunctor.kFlatObjects
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory) :
    Functor.whiskerLeft (kFlatQY (Y := Y))
        (Functor.bifunctorComparisonFlip (derivedPullbackTensorIso f).hom
          ((kFlatQY (Y := Y)).obj M₂)) =
      ((Functor.CommShift₂.flipIso (curryModelsPullbackOfTensorIso f)).app M₂).hom ≫
        (Functor.curry.map (modelsComparison f).hom).flipApp M₂ ≫
          ((Functor.CommShift₂.flipIso (curryModelsTensorOfPullbacksIso f)).app M₂).inv := by
  ext M₁
  change (derivedPullbackTensorIso f).hom.app ((kFlatQY (Y := Y)).obj M₁,
    (kFlatQY (Y := Y)).obj M₂) = _
  rw [derivedPullbackTensorIso_hom_app_kFlatQY]
  exact eq_id_comp_comp_id _

/-- Let `L` be K-flat. On K-flat objects `K`, the isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L`,
between the curried bifunctors, commutes with the shift. -/
theorem whiskerLeft_bifunctorComparisonFlip_kFlatQY_commShift_pinned
    (M₂ : (CochainComplex.KFlatBifunctor.kFlatObjects
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory) :
    letI := curriedModelsPullbackOfTensorCommShift₂Int f
    letI := curriedModelsTensorOfPullbacksCommShift₂Int f
    NatTrans.CommShift (show (curriedModelsPullbackOfTensor f).flip.obj M₂ ⟶
      (curriedModelsTensorOfPullbacks f).flip.obj M₂ from
        Functor.whiskerLeft (kFlatQY (Y := Y))
          (Functor.bifunctorComparisonFlip (derivedPullbackTensorIso f).hom
            ((kFlatQY (Y := Y)).obj M₂))) ℤ := by
  let := curriedModelsPullbackOfTensorCommShift₂Int f
  let := curriedModelsTensorOfPullbacksCommShift₂Int f
  let := curryModelsPullbackOfTensorCommShift₂Int f
  let := curryModelsTensorOfPullbacksCommShift₂Int f
  have hθ := (modelsComparisonCommShift₂ f).commShift_flipApp M₂
  have := Functor.CommShift.ofIso_compatibility
    ((Functor.CommShift₂.flipIso (curryModelsPullbackOfTensorIso f)).app M₂) ℤ
  have := Functor.CommShift.ofIso_compatibility
    ((Functor.CommShift₂.flipIso (curryModelsTensorOfPullbacksIso f)).app M₂) ℤ
  exact NatTrans.commShift_of_eq_conj
    ((Functor.CommShift₂.flipIso (curryModelsPullbackOfTensorIso f)).app M₂)
    ((Functor.CommShift₂.flipIso (curryModelsTensorOfPullbacksIso f)).app M₂)
    ((Functor.curry.map (modelsComparison f).hom).flipApp M₂)
    (whiskerLeft_bifunctorComparisonFlip_eq f M₂)

/-- Equal commutation data on the second functor give equal data on the composite. -/
private theorem commShift_comp_congr {C D E : Type*} [Category C] [Category D] [Category E]
    [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ] (F : C ⥤ D) (G : D ⥤ E) [F.CommShift ℤ]
    {d₁ d₂ : G.CommShift ℤ} (h : d₁ = d₂) :
    (letI := d₁; Functor.CommShift.comp F G : (F ⋙ G).CommShift ℤ) =
      (letI := d₂; Functor.CommShift.comp F G) :=
  h ▸ rfl

/-- The commutation of `Lf^*(- ⊗^L L)` on K-flat objects with the shift, as a composite. -/
theorem curriedModelsPullbackOfTensor_commShiftFlipObj
    (M₂ : (CochainComplex.KFlatBifunctor.kFlatObjects
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory) :
    letI := DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_commShift f
    letI := derivedTensorCommShift₂Int Y
    letI : ∀ L, ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).flip.obj
        L).CommShift ℤ := fun L ↦ (derivedTensorCommShift₂Int Y).commShiftFlipObj L
    (show (kFlatQY (Y := Y) ⋙
          ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).flip.obj
            ((kFlatQY (Y := Y)).obj M₂) ⋙
          DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)).CommShift ℤ from
        (curriedModelsPullbackOfTensorCommShift₂Int f).commShiftFlipObj M₂) =
      Functor.CommShift.comp _ _ := by
  let := DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_commShift f
  let := derivedTensorCommShift₂Int Y
  let : ∀ L, ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).flip.obj
      L).CommShift ℤ := fun L ↦ (derivedTensorCommShift₂Int Y).commShiftFlipObj L
  let := derivedPullbackAdditive f
  exact commShift_comp_congr _ _
    (Functor.CommShift₂.postcompInt_commShiftFlipObj (C₁ := DerivedCategory (Modules Y))
      (C₂ := DerivedCategory (Modules Y)) (D := DerivedCategory (Modules Y))
      (D' := DerivedCategory (Modules X))
      (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
      ((kFlatQY (Y := Y)).obj M₂))

/-- The commutation of `Lf^*(-) ⊗^L Lf^* L` on K-flat objects with the shift, as a composite. -/
theorem curriedModelsTensorOfPullbacks_commShiftFlipObj
    (M₂ : (CochainComplex.KFlatBifunctor.kFlatObjects
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory) :
    letI := DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_commShift f
    letI := derivedTensorCommShift₂Int X
    letI : ∀ L, ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).flip.obj
        L).CommShift ℤ := fun L ↦ (derivedTensorCommShift₂Int X).commShiftFlipObj L
    (show (kFlatQY (Y := Y) ⋙
          (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f ⋙
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).flip.obj
            ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj
              ((kFlatQY (Y := Y)).obj M₂)))).CommShift ℤ from
        (curriedModelsTensorOfPullbacksCommShift₂Int f).commShiftFlipObj M₂) =
      Functor.CommShift.comp _ _ := by
  let := DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_commShift f
  let := derivedTensorCommShift₂Int X
  let : ∀ L, ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).flip.obj
      L).CommShift ℤ := fun L ↦ (derivedTensorCommShift₂Int X).commShiftFlipObj L
  exact commShift_comp_congr _ _
    (Functor.CommShift₂.precomp₁₂_commShiftFlipObj (C' := DerivedCategory (Modules Y))
      (C := DerivedCategory (Modules X)) (D := DerivedCategory (Modules X))
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
      (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf) CommShift₂Setup.int
      ((kFlatQY (Y := Y)).obj M₂))

/-- Let `L` be K-flat. On K-flat objects `K`, the isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L`,
natural in `K`, commutes with the shift. -/
theorem whiskerLeft_bifunctorComparisonFlip_kFlatQY_commShift
    (M₂ : (CochainComplex.KFlatBifunctor.kFlatObjects
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory) :
    letI := DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_commShift f
    letI := derivedTensorCommShift₂Int Y
    letI := derivedTensorCommShift₂Int X
    letI : ∀ L, ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).flip.obj
        L).CommShift ℤ := fun L ↦ (derivedTensorCommShift₂Int Y).commShiftFlipObj L
    letI : ∀ L, ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).flip.obj
        L).CommShift ℤ := fun L ↦ (derivedTensorCommShift₂Int X).commShiftFlipObj L
    NatTrans.CommShift (Functor.whiskerLeft (kFlatQY (Y := Y))
      (Functor.bifunctorComparisonFlip (derivedPullbackTensorIso f).hom
        ((kFlatQY (Y := Y)).obj M₂))) ℤ :=
  NatTrans.commShift_of_eq_data (curriedModelsPullbackOfTensor_commShiftFlipObj f M₂)
    (curriedModelsTensorOfPullbacks_commShiftFlipObj f M₂) _
    (whiskerLeft_bifunctorComparisonFlip_kFlatQY_commShift_pinned f M₂)

/-- The comparison at a second argument in the image of `kFlatQY` commutes with the shift in the
first variable. -/
theorem bifunctorComparisonFlip_kFlatQY_commShift
    (M₂ : (CochainComplex.KFlatBifunctor.kFlatObjects
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory) :
    letI := DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_commShift f
    letI := derivedTensorCommShift₂Int Y
    letI := derivedTensorCommShift₂Int X
    letI : ∀ L, ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).flip.obj
        L).CommShift ℤ := fun L ↦ (derivedTensorCommShift₂Int Y).commShiftFlipObj L
    letI : ∀ L, ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).flip.obj
        L).CommShift ℤ := fun L ↦ (derivedTensorCommShift₂Int X).commShiftFlipObj L
    NatTrans.CommShift (Functor.bifunctorComparisonFlip (derivedPullbackTensorIso f).hom
      ((kFlatQY (Y := Y)).obj M₂)) ℤ := by
  let := DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_commShift f
  let := derivedTensorCommShift₂Int Y
  let := derivedTensorCommShift₂Int X
  let : ∀ L, ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).flip.obj
      L).CommShift ℤ := fun L ↦ (derivedTensorCommShift₂Int Y).commShiftFlipObj L
  let : ∀ L, ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).flip.obj
      L).CommShift ℤ := fun L ↦ (derivedTensorCommShift₂Int X).commShiftFlipObj L
  exact NatTrans.commShift_of_whiskerLeft (kFlatQY (Y := Y)) _
    (whiskerLeft_bifunctorComparisonFlip_kFlatQY_commShift f M₂)

/-- For each `L` in `D(O_Y)`, the isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L`, natural in `K`,
commutes with the shift. -/
theorem derivedPullbackTensorIso_bifunctorComparisonFlip_commShift
    (L : DerivedCategory (Modules Y)) :
    letI := DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_commShift f
    letI := derivedTensorCommShift₂Int Y
    letI := derivedTensorCommShift₂Int X
    letI : ∀ L, ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).flip.obj
        L).CommShift ℤ := fun L ↦ (derivedTensorCommShift₂Int Y).commShiftFlipObj L
    letI : ∀ L, ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).flip.obj
        L).CommShift ℤ := fun L ↦ (derivedTensorCommShift₂Int X).commShiftFlipObj L
    NatTrans.CommShift (Functor.bifunctorComparisonFlip (derivedPullbackTensorIso f).hom L) ℤ := by
  let := DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_commShift f
  let := derivedTensorCommShift₂Int Y
  let := derivedTensorCommShift₂Int X
  let : ∀ L, ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).flip.obj
      L).CommShift ℤ := fun L ↦ (derivedTensorCommShift₂Int Y).commShiftFlipObj L
  let : ∀ L, ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).flip.obj
      L).CommShift ℤ := fun L ↦ (derivedTensorCommShift₂Int X).commShiftFlipObj L
  exact Functor.commShift_bifunctorComparisonFlip_of_iso _
    ((kFlatQY (Y := Y)).objObjPreimageIso L).symm
    (bifunctorComparisonFlip_kFlatQY_commShift f ((kFlatQY (Y := Y)).objPreimage L))

end DCAG.Cohomology.DerivedPullbackTensor

end
