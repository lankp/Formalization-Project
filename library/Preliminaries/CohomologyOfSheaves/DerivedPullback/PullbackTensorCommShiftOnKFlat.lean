/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorCommShiftOnKFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Shift.CommShiftCompOfEqData
public import Preliminaries.Categories.Shift.CommShiftTwoWhisker
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftComparisons
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftDerivedToTensor

/-!
# The derived and the total tensor product on K-flat complexes

Let `(Z, O_Z)` be a ringed space and `P` a K-flat complex of `O_Z`-modules. For K-flat complexes
`L`, the morphism `P ⊗^L L ⟶ Tot(P ⊗ L)` commutes with the shift. In the first variable, the
morphism is written as the composite `thetaFirst` of transformations that commute with the shift.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.derivedTensorIsoOn`: the derived tensor product is the
  derived bifunctor of the tensor product.
* `DCAG.Cohomology.DerivedPullbackTensor.thetaSecond`,
  `DCAG.Cohomology.DerivedPullbackTensor.thetaFirst`: the morphism on K-flat complexes in the second
  and in the first variable.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.derivedToTensorNatTrans_app_eq_comparison`: on K-flat
  complexes, the morphism is the comparison of the derived bifunctor with the total tensor product.
* `DCAG.Cohomology.DerivedPullbackTensor.commShift_app_of_kFlat`,
  `DCAG.Cohomology.DerivedPullbackTensor.thetaFirst_commShift`: the commutation with the shift.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

/-- Cancel the three identities of a five-factor chain, over an abstract category. -/
private theorem chainFive {C : Type*} [Category* C] {W X Y : C} (s : W ⟶ X) (m : X ⟶ Y) :
    𝟙 W ≫ 𝟙 W ≫ s ≫ 𝟙 X ≫ m = s ≫ m := by
  simp

/-- Whiskering the inverse of a shift-compatible isomorphism on the left by a functor that
commutes with the shift gives a shift-compatible isomorphism. -/
private theorem isoWhiskerLeft_symm_hom_commShift {C D E : Type*} [Category* C] [Category* D]
    [Category* E] [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ] (H : C ⥤ D) [H.CommShift ℤ]
    {F G : D ⥤ E} [F.CommShift ℤ] [G.CommShift ℤ] (e : F ≅ G)
    (he : NatTrans.CommShift e.hom ℤ) :
    NatTrans.CommShift (Functor.isoWhiskerLeft H e.symm).hom ℤ := by
  dsimp only [Functor.isoWhiskerLeft_hom]
  infer_instance

attribute [local instance] HasDerivedCategory.standard

open AlgebraicGeometry.RingedSpace.KFlatDerivedPullback (Modules)

attribute [local instance] derivedTensorCommShift₂Int
  curriedComplexesDerivedTensorCommShift₂Int curriedComplexesTotalCommShift₂Int
  curryComplexesDerivedTensorCommShift₂Int curryComplexesTotalCommShift₂Int

variable (Z : RingedSpace.{u, u})
  [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The tensor product of `O_Z`-modules. It is reducible since it only abbreviates `sheafTensor`. -/
abbrev tensorOn : Modules Z ⥤ Modules Z ⥤ Modules Z :=
  DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf

/-- The derived category of `O_Z`-modules is the localization of the K-flat objects of the homotopy
category. -/
theorem kFlatQOn_isLocalization :
    (CochainComplex.KFlatBifunctor.kFlatQ (tensorOn Z)).IsLocalization
      (CochainComplex.KFlatBifunctor.kFlatQuasiIso (tensorOn Z)) :=
  DCAG.DerivedTensor.RingedSite.kFlatQ_isLocalization Z.sheaf

/-- The derived category of `O_Z`-modules is the localization of the objects of the homotopy
category that are K-flat in the first variable. -/
theorem kFlatQLeftOn_isLocalization :
    (CochainComplex.KFlatBifunctor.kFlatQLeft (tensorOn Z)).IsLocalization
      (CochainComplex.KFlatBifunctor.kFlatQuasiIsoLeft (tensorOn Z)) :=
  DCAG.DerivedTensor.RingedSite.kFlatQLeft_isLocalization Z.sheaf

attribute [local instance] kFlatQOn_isLocalization kFlatQLeftOn_isLocalization

/-! ### The derived tensor product as a derived bifunctor -/

/-- The derived bifunctor of the tensor product of `O_Z`-modules is the derived tensor product. -/
def derivedTensorIsoOn :
    CochainComplex.KFlatBifunctor.derivedBifunctor (tensorOn Z) ≅
      DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf :=
  DCAG.SheafOfModules.DerivedMonoidal.canonicalTensorIso Z.sheaf

/-- The isomorphism `derivedTensorIsoOn` commutes with the shifts in both variables. -/
theorem derivedTensorIsoOn_commShift₂ :
    NatTrans.CommShift₂Int (derivedTensorIsoOn Z).hom :=
  Functor.CommShift₂.ofIsoInt_commShift₂
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalTensorIso Z.sheaf)

/-- The inverse of `derivedTensorIsoOn`, at an object of the first variable, commutes with the
shift. -/
theorem derivedTensorIsoOn_app_inv_commShift (X : DerivedCategory (Modules Z)) :
    NatTrans.CommShift ((derivedTensorIsoOn Z).app X).inv ℤ := by
  have : NatTrans.CommShift ((derivedTensorIsoOn Z).app X).hom ℤ :=
    (derivedTensorIsoOn_commShift₂ Z).commShift_app X
  infer_instance

/-- The isomorphism `derivedTensorIsoOn` at an object of the second variable. -/
def derivedTensorFlipIsoOn (X : DerivedCategory (Modules Z)) :
    (CochainComplex.KFlatBifunctor.derivedBifunctor (tensorOn Z)).flip.obj X ≅
      (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf).flip.obj X :=
  ((flipFunctor _ _ _).mapIso (derivedTensorIsoOn Z)).app X

/-- The isomorphism `derivedTensorFlipIsoOn` commutes with the shift. -/
theorem derivedTensorFlipIsoOn_commShift (X : DerivedCategory (Modules Z)) :
    NatTrans.CommShift (derivedTensorFlipIsoOn Z X).hom ℤ :=
  (derivedTensorIsoOn_commShift₂ Z).commShift_flipApp X

/-- Hence its inverse is shift-compatible. -/
theorem derivedTensorFlipIsoOn_inv_commShift (X : DerivedCategory (Modules Z)) :
    NatTrans.CommShift (derivedTensorFlipIsoOn Z X).inv ℤ := by
  have := derivedTensorFlipIsoOn_commShift Z X
  infer_instance

/-! ### The canonical map on a pair of K-flat complexes -/

/-- For K-flat complexes `K` and `L`, the morphism `K ⊗^L L ⟶ Tot(K ⊗ L)` is the comparison of the
derived bifunctor with the total tensor product, under `derivedTensorIsoOn`. -/
theorem derivedToTensorNatTrans_app_eq_comparison
    (K L : CochainComplex (Modules Z) ℤ)
    (hK : CochainComplex.KFlatBifunctor.KFlat (tensorOn Z) K)
    (hL : CochainComplex.KFlatBifunctor.KFlat (tensorOn Z) L) :
    (derivedToTensorNatTrans Z).app (K, L) =
      (((derivedTensorIsoOn Z).app (DerivedCategory.Q.obj K)).app
          (DerivedCategory.Q.obj L)).inv ≫
        (CochainComplex.KFlatBifunctor.comparison (tensorOn Z) K L
          (DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat Z.sheaf hK) hL).hom := by
  have hcomp : (derivedToTensorNatTrans Z).app (K, L) =
      ((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct Z.sheaf).comparison
        K L hK hL).hom :=
    (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
      Z.sheaf).toTensor_eq_comparison K L hK hL
  have hiso : (((derivedTensorIsoOn Z).app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L)).hom =
      (CochainComplex.KFlatBifunctor.comparisonRight (tensorOn Z) K L hL).hom ≫
        ((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct Z.sheaf).comparison
          K L hK hL).inv :=
    DCAG.SheafOfModules.DerivedMonoidal.derivedBifunctorTensorIso_hom_app_app Z.sheaf
      (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct Z.sheaf) K L hK hL
  refine hcomp.trans ((Iso.eq_inv_comp _).2 ?_)
  exact (congrArg (fun t ↦ t ≫
      ((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct Z.sheaf).comparison
        K L hK hL).hom) hiso).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (fun t ↦
          (CochainComplex.KFlatBifunctor.comparisonRight (tensorOn Z) K L hL).hom ≫ t)
          (Iso.inv_hom_id _)).trans
        ((Category.comp_id _).trans
          (congrArg Iso.hom (CochainComplex.KFlatBifunctor.comparisonRight_eq_comparison
            (tensorOn Z) K L
            (DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat Z.sheaf hK) hL)))))

/-! ### The K-flat complexes are left K-flat -/

/-- The functor from K-flat complexes to complexes that are K-flat in the first variable. It is
reducible since it only abbreviates a lift to a full subcategory. -/
abbrev kFlatToLeftOn :
    (kFlatComplexesOn Z).FullSubcategory ⥤
      (CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).FullSubcategory :=
  (CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).lift
    (kFlatComplexesOn Z).ι
    (fun P ↦ DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat Z.sheaf P.2)

/-- The functor `kFlatToLeftOn` commutes with the shift. -/
@[instance_reducible]
def kFlatToLeftOnCommShift : (kFlatToLeftOn Z).CommShift ℤ :=
  Functor.CommShift.ofComp
    ((CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).liftCompιIso
      (kFlatComplexesOn Z).ι
      (fun P ↦ DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat Z.sheaf P.2)) ℤ

attribute [local instance] kFlatToLeftOnCommShift

/-- The isomorphism of `kFlatToLeftOn` followed by the inclusion with the inclusion of the K-flat
complexes commutes with the shift. -/
theorem kFlatToLeftOnCompι_commShift :
    NatTrans.CommShift
      ((CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).liftCompιIso
        (kFlatComplexesOn Z).ι
        (fun P ↦ DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat Z.sheaf P.2)).hom ℤ :=
  Functor.CommShift.ofComp_compatibility _ _

/-- The inverse of that identification is shift-compatible too. -/
theorem kFlatToLeftOnCompι_inv_commShift :
    NatTrans.CommShift
      ((CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).liftCompιIso
        (kFlatComplexesOn Z).ι
        (fun P ↦ DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat Z.sheaf P.2)).inv ℤ := by
  have := kFlatToLeftOnCompι_commShift Z
  infer_instance

variable (P : (kFlatComplexesOn Z).FullSubcategory)

/-! ### The first condition: the second variable, at a fixed K-flat first factor -/

/-- The bifunctor `P ⊗^L -` on K-flat complexes, in its two curried forms. -/
def sourceSecondIso :=
  Functor.isoWhiskerLeft (kFlatComplexesOn Z).ι
    ((curryComplexesDerivedTensorIso Z).app ((kFlatComplexesOn Z).ι.obj P)).symm

/-- `sourceSecondIso` is shift-compatible: `curryComplexesDerivedTensorCommShift₂Int` is a
transport along `curryComplexesDerivedTensorIso`, so that isomorphism is shift-compatible by
construction. -/
theorem sourceSecondIso_commShift : NatTrans.CommShift (sourceSecondIso Z P).hom ℤ :=
  isoWhiskerLeft_symm_hom_commShift _ _
    ((Functor.CommShift₂.ofIsoInt_commShift₂ (curryComplexesDerivedTensorIso Z)).commShift_app _)

/-- The reassociation of the target of the first condition. -/
def targetSecondIso :=
  Functor.isoWhiskerLeft (kFlatComplexesOn Z).ι
    ((curryComplexesTotalIso Z).app ((kFlatComplexesOn Z).ι.obj P)).symm

/-- The isomorphism `targetSecondIso` commutes with the shift. -/
theorem targetSecondIso_commShift : NatTrans.CommShift (targetSecondIso Z P).hom ℤ :=
  isoWhiskerLeft_symm_hom_commShift _ _
    ((Functor.CommShift₂.ofIsoInt_commShift₂ (curryComplexesTotalIso Z)).commShift_app _)

/-- The morphism `P ⊗^L L ⟶ Tot(P ⊗ L)`, natural in the K-flat complex `L`, as a composite of
`derivedTensorIsoOn` and the comparison of the derived bifunctor. -/
def thetaSecond :
    (kFlatComplexesOn Z).ι ⋙
        (curriedComplexesDerivedTensor Z).obj ((kFlatComplexesOn Z).ι.obj P) ⟶
      (kFlatComplexesOn Z).ι ⋙
        (curriedComplexesTotal Z).obj ((kFlatComplexesOn Z).ι.obj P) :=
  (Functor.associator (kFlatComplexesOn Z).ι DerivedCategory.Q
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf).obj
        (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P)))).inv ≫
    Functor.whiskerLeft (CochainComplex.KFlatBifunctor.kFlatComplexQ (tensorOn Z))
        ((derivedTensorIsoOn Z).app
          (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P))).inv ≫
      (CochainComplex.KFlatBifunctor.comparisonSecond (tensorOn Z)
        ((kFlatComplexesOn Z).ι.obj P)
        (DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat Z.sheaf P.2)).hom

/-- The first factor of `thetaSecond` is shift-compatible. -/
theorem secondAssoc_commShift :
    NatTrans.CommShift (Functor.associator (kFlatComplexesOn Z).ι DerivedCategory.Q
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf).obj
        (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P)))).inv ℤ := by
  infer_instance

/-- The second factor of `thetaSecond` is shift-compatible. -/
theorem secondConj_commShift :
    NatTrans.CommShift (Functor.whiskerLeft
      (CochainComplex.KFlatBifunctor.kFlatComplexQ (tensorOn Z))
      ((derivedTensorIsoOn Z).app
        (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P))).inv) ℤ := by
  have := derivedTensorIsoOn_app_inv_commShift Z
    (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P))
  infer_instance

/-- The transformation `thetaSecond` commutes with the shift. -/
theorem thetaSecond_commShift : NatTrans.CommShift (thetaSecond Z P) ℤ := by
  unfold thetaSecond
  exact CategoryTheory.NatTrans.commShift_comp_of_eq_data _ _ (secondAssoc_commShift Z P)
    (CategoryTheory.NatTrans.commShift_comp_of_eq_data _ _ (secondConj_commShift Z P)
      (CochainComplex.KFlatBifunctor.comparisonSecond_commShift (tensorOn Z)
        ((kFlatComplexesOn Z).ι.obj P)
        (DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat Z.sheaf P.2)))

/-- The component of the transformation the first condition is about. -/
theorem whiskerLeft_curry_app (L : (kFlatComplexesOn Z).FullSubcategory) :
    (Functor.whiskerLeft (kFlatComplexesOn Z).ι
        ((Functor.curry.map (derivedToTensorNatTrans Z)).app
          ((kFlatComplexesOn Z).ι.obj P))).app L =
      (derivedToTensorNatTrans Z).app
        ((kFlatComplexesOn Z).ι.obj P, (kFlatComplexesOn Z).ι.obj L) := rfl

/-- On K-flat complexes, the morphism `P ⊗^L L ⟶ Tot(P ⊗ L)`, natural in `L`, is `thetaSecond` up to
the isomorphisms `sourceSecondIso` and `targetSecondIso`. -/
theorem thetaSecond_eq :
    Functor.whiskerLeft (kFlatComplexesOn Z).ι
        ((Functor.curry.map (derivedToTensorNatTrans Z)).app
          ((kFlatComplexesOn Z).ι.obj P)) =
      (sourceSecondIso Z P).hom ≫ thetaSecond Z P ≫ (targetSecondIso Z P).inv :=
  NatTrans.ext (funext fun L ↦
    ((whiskerLeft_curry_app Z P L).trans
        (derivedToTensorNatTrans_app_eq_comparison Z ((kFlatComplexesOn Z).ι.obj P)
          ((kFlatComplexesOn Z).ι.obj L) P.2 L.2)).trans
      (((Category.id_comp _).trans ((Category.comp_id _).trans (Category.id_comp _))).trans
          (congrArg
            (fun t ↦ ((((derivedTensorIsoOn Z).app
                (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P))).inv.app
                  (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj L))) ≫ t))
            (CochainComplex.KFlatBifunctor.comparisonSecond_hom_app (tensorOn Z)
              ((kFlatComplexesOn Z).ι.obj P)
              (DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat Z.sheaf P.2) L))).symm)

/-- Let `P` be a K-flat complex. The morphism `P ⊗^L L ⟶ Tot(P ⊗ L)`, for K-flat complexes `L`,
commutes with the shift. -/
theorem commShift_app_of_kFlat :
    NatTrans.CommShift (Functor.whiskerLeft (kFlatComplexesOn Z).ι
      ((Functor.curry.map (derivedToTensorNatTrans Z)).app
        ((kFlatComplexesOn Z).ι.obj P))) ℤ := by
  have := sourceSecondIso_commShift Z P
  have := targetSecondIso_commShift Z P
  have := thetaSecond_commShift Z P
  exact NatTrans.commShift_of_eq_conj (sourceSecondIso Z P) (targetSecondIso Z P)
    (thetaSecond Z P) (thetaSecond_eq Z P)

/-! ### The second condition: the first variable, at a fixed K-flat second factor -/

/-- The functor `- ⊗^L K` on complexes, in its two curried forms. -/
def curryDerivedTensorFlip (K : CochainComplex (Modules Z) ℤ) :
    (curriedComplexesDerivedTensor Z).flip.obj K ≅
      (Functor.curry.obj (DerivedCategory.Q.prod DerivedCategory.Q ⋙ Functor.uncurry.obj
        (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf))).flip.obj K :=
  ((flipFunctor _ _ _).mapIso (curryComplexesDerivedTensorIso Z)).app K

/-- The isomorphism `curryDerivedTensorFlip` commutes with the shift. -/
theorem curryDerivedTensorFlip_commShift (K : CochainComplex (Modules Z) ℤ) :
    NatTrans.CommShift (curryDerivedTensorFlip Z K).hom ℤ :=
  (Functor.CommShift₂.ofIsoInt_commShift₂
    (curryComplexesDerivedTensorIso Z)).commShift_flipApp K

/-- The functor `Tot(- ⊗ K)` on complexes, in its two curried forms. -/
def curryTotalFlip (K : CochainComplex (Modules Z) ℤ) :
    (curriedComplexesTotal Z).flip.obj K ≅
      (Functor.curry.obj
        (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf) ⋙
          DerivedCategory.Q)).flip.obj K :=
  ((flipFunctor _ _ _).mapIso (curryComplexesTotalIso Z)).app K

/-- `curryTotalFlip` is shift-compatible, for the same reason. -/
theorem curryTotalFlip_commShift (K : CochainComplex (Modules Z) ℤ) :
    NatTrans.CommShift (curryTotalFlip Z K).hom ℤ :=
  (Functor.CommShift₂.ofIsoInt_commShift₂ (curryComplexesTotalIso Z)).commShift_flipApp K

/-- The reassociation of the source of the second condition. -/
def sourceFirstIso :=
  Functor.isoWhiskerLeft (kFlatComplexesOn Z).ι
    (curryDerivedTensorFlip Z ((kFlatComplexesOn Z).ι.obj P)).symm

/-- `sourceFirstIso` is shift-compatible. -/
theorem sourceFirstIso_commShift : NatTrans.CommShift (sourceFirstIso Z P).hom ℤ :=
  isoWhiskerLeft_symm_hom_commShift _ _ (curryDerivedTensorFlip_commShift Z _)

/-- The reassociation of the target of the second condition. -/
def targetFirstIso :=
  Functor.isoWhiskerLeft (kFlatComplexesOn Z).ι
    (curryTotalFlip Z ((kFlatComplexesOn Z).ι.obj P)).symm

/-- `targetFirstIso` is shift-compatible. -/
theorem targetFirstIso_commShift : NatTrans.CommShift (targetFirstIso Z P).hom ℤ :=
  isoWhiskerLeft_symm_hom_commShift _ _ (curryTotalFlip_commShift Z _)

/-- The first part of `thetaFirst`: the isomorphism of the derived tensor product with the derived
bifunctor, on complexes that are K-flat in the first variable. -/
def thetaFirstLegOne :
    (kFlatComplexesOn Z).ι ⋙
        (curriedComplexesDerivedTensor Z).flip.obj ((kFlatComplexesOn Z).ι.obj P) ⟶
      (kFlatToLeftOn Z ⋙
          (CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).ι) ⋙
        (DerivedCategory.Q ⋙
          (CochainComplex.KFlatBifunctor.derivedBifunctor (tensorOn Z)).flip.obj
            (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P))) :=
  (Functor.associator (kFlatComplexesOn Z).ι DerivedCategory.Q
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf).flip.obj
        (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P)))).inv ≫
    Functor.whiskerLeft (CochainComplex.KFlatBifunctor.kFlatComplexQ (tensorOn Z))
        (derivedTensorFlipIsoOn Z
          (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P))).inv ≫
      (Functor.associator (kFlatComplexesOn Z).ι DerivedCategory.Q
          ((CochainComplex.KFlatBifunctor.derivedBifunctor (tensorOn Z)).flip.obj
            (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P)))).hom ≫
        Functor.whiskerRight
          ((CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).liftCompιIso
            (kFlatComplexesOn Z).ι
            (fun P ↦ DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat Z.sheaf P.2)).inv
          (DerivedCategory.Q ⋙
            (CochainComplex.KFlatBifunctor.derivedBifunctor (tensorOn Z)).flip.obj
              (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P)))

/-- The first factor of `thetaFirstLegOne` is shift-compatible. -/
theorem firstAssocOne_commShift :
    NatTrans.CommShift (Functor.associator (kFlatComplexesOn Z).ι DerivedCategory.Q
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf).flip.obj
        (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P)))).inv ℤ := by
  infer_instance

/-- The second factor of `thetaFirstLegOne` is shift-compatible. -/
theorem firstConj_commShift :
    NatTrans.CommShift (Functor.whiskerLeft
      (CochainComplex.KFlatBifunctor.kFlatComplexQ (tensorOn Z))
      (derivedTensorFlipIsoOn Z
        (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P))).inv) ℤ := by
  have := derivedTensorFlipIsoOn_inv_commShift Z
    (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P))
  infer_instance

/-- The third factor of `thetaFirstLegOne` is shift-compatible. -/
theorem firstAssocTwo_commShift :
    NatTrans.CommShift (Functor.associator (kFlatComplexesOn Z).ι DerivedCategory.Q
      ((CochainComplex.KFlatBifunctor.derivedBifunctor (tensorOn Z)).flip.obj
        (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P)))).hom ℤ := by
  infer_instance

/-- The fourth factor of `thetaFirstLegOne` is shift-compatible. -/
theorem firstIncl_commShift :
    NatTrans.CommShift (Functor.whiskerRight
      ((CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).liftCompιIso
        (kFlatComplexesOn Z).ι
        (fun P ↦ DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat Z.sheaf P.2)).inv
      (DerivedCategory.Q ⋙
        (CochainComplex.KFlatBifunctor.derivedBifunctor (tensorOn Z)).flip.obj
          (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P)))) ℤ := by
  have := kFlatToLeftOnCompι_inv_commShift Z
  infer_instance

/-- `thetaFirstLegOne` is shift-compatible. -/
theorem thetaFirstLegOne_commShift : NatTrans.CommShift (thetaFirstLegOne Z P) ℤ := by
  unfold thetaFirstLegOne
  exact CategoryTheory.NatTrans.commShift_comp_of_eq_data _ _ (firstAssocOne_commShift Z P)
    (CategoryTheory.NatTrans.commShift_comp_of_eq_data _ _ (firstConj_commShift Z P)
      (CategoryTheory.NatTrans.commShift_comp_of_eq_data _ _ (firstAssocTwo_commShift Z P)
        (firstIncl_commShift Z P)))

/-- The second part of `thetaFirst`: the comparison of the derived bifunctor with the total tensor
product, on complexes that are K-flat in the first variable. -/
def thetaFirstLegTwo :
    (kFlatToLeftOn Z ⋙
          (CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).ι) ⋙
        (DerivedCategory.Q ⋙
          (CochainComplex.KFlatBifunctor.derivedBifunctor (tensorOn Z)).flip.obj
            (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P))) ⟶
      (kFlatComplexesOn Z).ι ⋙
        (curriedComplexesTotal Z).flip.obj ((kFlatComplexesOn Z).ι.obj P) :=
  (Functor.associator (kFlatToLeftOn Z)
      (CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).ι
      (DerivedCategory.Q ⋙
        (CochainComplex.KFlatBifunctor.derivedBifunctor (tensorOn Z)).flip.obj
          (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P)))).hom ≫
    Functor.whiskerLeft (kFlatToLeftOn Z)
        (Functor.associator
          (CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).ι DerivedCategory.Q
          ((CochainComplex.KFlatBifunctor.derivedBifunctor (tensorOn Z)).flip.obj
            (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P)))).inv ≫
      Functor.whiskerLeft (kFlatToLeftOn Z)
          (CochainComplex.KFlatBifunctor.comparisonFirst (tensorOn Z)
            ((kFlatComplexesOn Z).ι.obj P) P.2).hom ≫
        (Functor.associator (kFlatToLeftOn Z)
            (CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).ι
            ((CochainComplex.KFlatBifunctor.totalBifunctor (tensorOn Z)).flip.obj
              ((kFlatComplexesOn Z).ι.obj P) ⋙ DerivedCategory.Q)).inv ≫
          Functor.whiskerRight
            ((CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).liftCompιIso
              (kFlatComplexesOn Z).ι
              (fun P ↦ DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat Z.sheaf P.2)).hom
            ((CochainComplex.KFlatBifunctor.totalBifunctor (tensorOn Z)).flip.obj
              ((kFlatComplexesOn Z).ι.obj P) ⋙ DerivedCategory.Q)

/-- The first factor of `thetaFirstLegTwo` is shift-compatible. -/
theorem firstAssocThree_commShift :
    NatTrans.CommShift (Functor.associator (kFlatToLeftOn Z)
      (CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).ι
      (DerivedCategory.Q ⋙
        (CochainComplex.KFlatBifunctor.derivedBifunctor (tensorOn Z)).flip.obj
          (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P)))).hom ℤ := by
  infer_instance

/-- The second factor of `thetaFirstLegTwo` is shift-compatible. -/
theorem firstAssocFour_commShift :
    NatTrans.CommShift (Functor.whiskerLeft (kFlatToLeftOn Z)
      (Functor.associator
        (CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).ι DerivedCategory.Q
        ((CochainComplex.KFlatBifunctor.derivedBifunctor (tensorOn Z)).flip.obj
          (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P)))).inv) ℤ := by
  infer_instance

/-- The third factor of `thetaFirstLegTwo` is shift-compatible, by
`CochainComplex.KFlatBifunctor.comparisonFirst_commShift`. -/
theorem firstComparison_commShift :
    NatTrans.CommShift (Functor.whiskerLeft (kFlatToLeftOn Z)
      (CochainComplex.KFlatBifunctor.comparisonFirst (tensorOn Z)
        ((kFlatComplexesOn Z).ι.obj P) P.2).hom) ℤ := by
  have := CochainComplex.KFlatBifunctor.comparisonFirst_commShift (tensorOn Z)
    ((kFlatComplexesOn Z).ι.obj P) P.2
  infer_instance

/-- The fourth factor of `thetaFirstLegTwo` is shift-compatible. -/
theorem firstAssocFive_commShift :
    NatTrans.CommShift (Functor.associator (kFlatToLeftOn Z)
      (CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).ι
      ((CochainComplex.KFlatBifunctor.totalBifunctor (tensorOn Z)).flip.obj
        ((kFlatComplexesOn Z).ι.obj P) ⋙ DerivedCategory.Q)).inv ℤ := by
  infer_instance

/-- The fifth factor of `thetaFirstLegTwo` is shift-compatible. -/
theorem firstInclBack_commShift :
    NatTrans.CommShift (Functor.whiskerRight
      ((CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).liftCompιIso
        (kFlatComplexesOn Z).ι
        (fun P ↦ DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat Z.sheaf P.2)).hom
      ((CochainComplex.KFlatBifunctor.totalBifunctor (tensorOn Z)).flip.obj
        ((kFlatComplexesOn Z).ι.obj P) ⋙ DerivedCategory.Q)) ℤ := by
  have := kFlatToLeftOnCompι_commShift Z
  infer_instance

/-- `thetaFirstLegTwo` is shift-compatible. -/
theorem thetaFirstLegTwo_commShift : NatTrans.CommShift (thetaFirstLegTwo Z P) ℤ := by
  unfold thetaFirstLegTwo
  exact CategoryTheory.NatTrans.commShift_comp_of_eq_data _ _ (firstAssocThree_commShift Z P)
    (CategoryTheory.NatTrans.commShift_comp_of_eq_data _ _ (firstAssocFour_commShift Z P)
      (CategoryTheory.NatTrans.commShift_comp_of_eq_data _ _ (firstComparison_commShift Z P)
        (CategoryTheory.NatTrans.commShift_comp_of_eq_data _ _ (firstAssocFive_commShift Z P)
          (firstInclBack_commShift Z P))))

/-- The morphism `K ⊗^L P ⟶ Tot(K ⊗ P)`, natural in the K-flat complex `K`, as a composite of two
parts. -/
def thetaFirst :
    (kFlatComplexesOn Z).ι ⋙
        (curriedComplexesDerivedTensor Z).flip.obj ((kFlatComplexesOn Z).ι.obj P) ⟶
      (kFlatComplexesOn Z).ι ⋙
        (curriedComplexesTotal Z).flip.obj ((kFlatComplexesOn Z).ι.obj P) :=
  thetaFirstLegOne Z P ≫ thetaFirstLegTwo Z P

/-- `thetaFirst` is shift-compatible. -/
theorem thetaFirst_commShift : NatTrans.CommShift (thetaFirst Z P) ℤ := by
  unfold thetaFirst
  exact CategoryTheory.NatTrans.commShift_comp_of_eq_data _ _ (thetaFirstLegOne_commShift Z P)
    (thetaFirstLegTwo_commShift Z P)

/-- The components of `derivedTensorFlipIsoOn` are those of `derivedTensorIsoOn`. -/
theorem derivedTensorFlipIsoOn_inv_app (X Y : DerivedCategory (Modules Z)) :
    (derivedTensorFlipIsoOn Z X).inv.app Y =
      (((derivedTensorIsoOn Z).app Y).app X).inv := rfl

/-- The components of `thetaFirstLegOne`, as a composite. -/
theorem thetaFirstLegOne_app_factors (K : (kFlatComplexesOn Z).FullSubcategory) :
    (thetaFirstLegOne Z P).app K =
      𝟙 (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf).flip.obj
            (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P))).obj
          (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj K))) ≫
        (derivedTensorFlipIsoOn Z
              (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P))).inv.app
            (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj K)) ≫
          𝟙 ((DerivedCategory.Q ⋙
                (CochainComplex.KFlatBifunctor.derivedBifunctor (tensorOn Z)).flip.obj
                  (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P))).obj
              ((kFlatComplexesOn Z).ι.obj K)) ≫
            (DerivedCategory.Q ⋙
                (CochainComplex.KFlatBifunctor.derivedBifunctor (tensorOn Z)).flip.obj
                  (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P))).map
              (((CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).liftCompιIso
                (kFlatComplexesOn Z).ι
                (fun P ↦
                  DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat Z.sheaf P.2)).inv.app K) :=
  rfl

/-- The component of `thetaFirstLegTwo`, factor by factor. -/
theorem thetaFirstLegTwo_app_factors (K : (kFlatComplexesOn Z).FullSubcategory) :
    (thetaFirstLegTwo Z P).app K =
      𝟙 _ ≫ 𝟙 _ ≫ (CochainComplex.KFlatBifunctor.comparisonFirst (tensorOn Z)
            ((kFlatComplexesOn Z).ι.obj P) P.2).hom.app ((kFlatToLeftOn Z).obj K) ≫
        𝟙 _ ≫ ((CochainComplex.KFlatBifunctor.totalBifunctor (tensorOn Z)).flip.obj
            ((kFlatComplexesOn Z).ι.obj P) ⋙ DerivedCategory.Q).map
          (((CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).liftCompιIso
            (kFlatComplexesOn Z).ι
            (fun P ↦ DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat Z.sheaf P.2)).hom.app
              K) := rfl

/-- The components of `thetaFirstLegTwo`, as a composite. -/
theorem thetaFirstLegTwo_app (K : (kFlatComplexesOn Z).FullSubcategory) :
    (thetaFirstLegTwo Z P).app K =
      (CochainComplex.KFlatBifunctor.comparisonFirst (tensorOn Z)
          ((kFlatComplexesOn Z).ι.obj P) P.2).hom.app ((kFlatToLeftOn Z).obj K) ≫
        ((CochainComplex.KFlatBifunctor.totalBifunctor (tensorOn Z)).flip.obj
            ((kFlatComplexesOn Z).ι.obj P) ⋙ DerivedCategory.Q).map
          (((CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z)).liftCompιIso
            (kFlatComplexesOn Z).ι
            (fun P ↦ DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat Z.sheaf P.2)).hom.app
              K) :=
  (thetaFirstLegTwo_app_factors Z P K).trans (chainFive _ _)

/-- The component of the transformation the second condition is about. -/
theorem whiskerLeft_curry_flipApp (K : (kFlatComplexesOn Z).FullSubcategory) :
    (Functor.whiskerLeft (kFlatComplexesOn Z).ι
        ((Functor.curry.map (derivedToTensorNatTrans Z)).flipApp
          ((kFlatComplexesOn Z).ι.obj P))).app K =
      (derivedToTensorNatTrans Z).app
        ((kFlatComplexesOn Z).ι.obj K, (kFlatComplexesOn Z).ι.obj P) := rfl

/-- The component of the conjugate of `thetaFirst`, factor by factor. -/
theorem conjFirst_app_factors (K : (kFlatComplexesOn Z).FullSubcategory) :
    ((sourceFirstIso Z P).hom ≫ thetaFirst Z P ≫ (targetFirstIso Z P).inv).app K =
      𝟙 _ ≫ (thetaFirst Z P).app K ≫ 𝟙 _ := rfl

end DCAG.Cohomology.DerivedPullbackTensor

end
