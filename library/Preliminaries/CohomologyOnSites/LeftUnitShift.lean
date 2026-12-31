/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Shift.CommShiftTwoDataTransport
public import Preliminaries.Categories.Shift.DetectingCommShift
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftAssemblyFlip
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftFlipApp
public import Preliminaries.CohomologyOfSheaves.DerivedQCoh.StructureSheafAsADerivedUnit
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftUnitFlatSingle
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftUnitorNaturality
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.SheavesOfModules.TensorAndDuals.FlatPullback
public import Preliminaries.SheavesOfModules.TensorExactness

/-!
# The left unit of the derived tensor product and the shifts

For a ringed space `Z`, the isomorphism $\mathcal O_Z \otimes^{\mathbf L} L \cong L$ of AxiomMath
(Stacks 0FPT) commutes with the shifts of `L`.

## Main results

* `CochainComplex.commShift_of_ιMapBifunctor_singleLeft`: the criterion for complexes.
* `DCAG.Cohomology.DerivedPullbackTensor.commShift_leftUnitTrans`: the statement above.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace CochainComplex

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : D ⥤ C ⥤ C) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ : CochainComplex D ℤ) (K₂ : CochainComplex C ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ F (ComplexShape.up ℤ)]

/-- A transformation from the total complex of `F(K, L)` to `L`, natural in `L`, for a complex `K`
concentrated in degree zero, given on the summand `F(K⁰, Lⁿ)` by a morphism `σ` independent of the
complex, commutes with the shifts of `L`. -/
theorem commShift_of_ιMapBifunctor_singleLeft (K : CochainComplex D ℤ)
    (hK : ∀ p : ℤ, p ≠ 0 → IsZero (K.X p))
    (Φ : F.map₂CochainComplex.obj K ⟶ 𝟭 (CochainComplex C ℤ))
    (σ : ∀ B : C, (F.obj (K.X 0)).obj B ⟶ B)
    (hΦ : ∀ (L : CochainComplex C ℤ) (n : ℤ) (h : 0 + n = n),
      HomologicalComplex.ιMapBifunctor K L F (ComplexShape.up ℤ) 0 n n h ≫ (Φ.app L).f n =
        σ (L.X n)) :
    NatTrans.CommShift Φ ℤ where
  shift_comm m := by
    ext L d
    dsimp
    refine HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦ ?_
    rw [Functor.commShiftIso_id_hom_app, HomologicalComplex.id_f]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.comp_id _).symm)
    by_cases hp : p = 0
    · subst hp
      obtain rfl : q = d := by simpa using h
      have e₁ := ι_mapBifunctorShift₂Iso_hom_f K L F m 0 q q h (q + m) (q + m) rfl rfl
      have e₂ : ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) m).map (Φ.app L)).f q =
          (Φ.app L).f (q + m) := rfl
      refine Eq.trans ?_ (hΦ _ q h).symm
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (Φ.app L).f (q + m)) e₁).trans ?_)
      simp only [shiftFunctor_obj_X', Functor.id_obj, shiftFunctor_obj_X, zero_mul,
        Int.negOnePow_zero, shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
        CategoryTheory.Functor.map_id, Iso.refl_inv, Category.comp_id, Category.id_comp, one_smul]
      exact hΦ L (q + m) (by lia)
    · exact (Functor.map_isZero (F.flip.obj ((CategoryTheory.shiftFunctor _ m).obj L |>.X q))
        (hK p hp)).eq_of_src _ _

end CochainComplex

attribute [local instance] HasDerivedCategory.standard

universe u

namespace DCAG.DerivedTensor.RingedSite

variable (X : RingedSite.{u, u, u}) [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u} X.O).obj A).Additive]
  [∀ (K L : CochainComplex (Modules X.O) ℤ), HomologicalComplex.HasMapBifunctor K L
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O) (ComplexShape.up ℤ)]

/-- The unit law from the total complex of $\mathcal O[0] \otimes L$ to `L`, natural in the
complex `L`. -/
def leftUnitComplexNatTrans :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u} X.O).map₂CochainComplex.obj
        (unitComplex X) ⟶ 𝟭 (CochainComplex (Modules X.O) ℤ) :=
  (HomologicalComplex.mapBifunctorSingleLeftNatIso
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O)
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).hom ≫
    (NatIso.mapHomologicalComplex (DCAG.SheafOfModules.unitSheafTensorNatIso.{u, u} (Y := X))
      (ComplexShape.up ℤ)).hom ≫
        (Functor.mapHomologicalComplexIdIso (Modules X.O) (ComplexShape.up ℤ)).hom

/-- For a complex `L` of modules, the component at `L` of the unit law
$\mathcal O[0] \otimes L \to L$ is the exchange of the two factors followed by the right unit
isomorphism $L \otimes \mathcal O[0] \cong L$. -/
lemma leftUnitComplexNatTrans_app (L : CochainComplex (Modules X.O) ℤ) :
    (leftUnitComplexNatTrans X).app L =
      (DCAG.SheafOfModules.Tensor.tensorComplexFlipIso X.O (unitComplex X) L).hom ≫
        (DCAG.SheafOfModules.tensorComplexUnitIso X.O L).hom :=
  (tensorComplexFlipIso_tensorComplexUnitIso X L).symm

/-- The unit law of complexes commutes with the shifts. -/
instance instCommShiftLeftUnitComplexNatTrans :
    NatTrans.CommShift (leftUnitComplexNatTrans X) ℤ :=
  CochainComplex.commShift_of_ιMapBifunctor_singleLeft
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O) (unitComplex X)
    (fun p hp ↦ HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ p hp)
    (leftUnitComplexNatTrans X)
    (fun B ↦ ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).map
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).hom).app B ≫
      (DCAG.SheafOfModules.unitSheafTensorNatIso.{u, u} (Y := X)).hom.app B)
    (fun L n h ↦ by
      let F := DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O
      let 𝒪 := SheafOfModules.unit.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)
      let l := (DCAG.SheafOfModules.unitSheafTensorNatIso.{u, u} (Y := X)).hom.app (L.X n)
      have e : ((leftUnitComplexNatTrans X).app L).f n =
          (HomologicalComplex.singleLeftXIso F 𝒪 L n).hom ≫ l :=
        congrArg ((HomologicalComplex.singleLeftXIso F 𝒪 L n).hom ≫ ·) (Category.comp_id l)
      exact (congrArg (HomologicalComplex.singleLeftι F 𝒪 L n ≫ ·) e).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ l)
          (HomologicalComplex.singleLeftι_singleLeftXIso_hom F 𝒪 L n))))

end DCAG.DerivedTensor.RingedSite

namespace DCAG.Cohomology.DerivedPullbackTensor

open DCAG.DerivedTensor.RingedSite DCAG.RingedSpace

variable (Z : RingedSpace.{u, u})
  [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A transformation `η : F ⟶ 𝟭` commutes with the shifts if, on the objects of a category `V` that
reach every object, it is the composite of transformations that do. -/
private lemma commShift_of_comparison {V C H : Type*} [Category* V] [Category* C] [Category* H]
    [HasShift V ℤ] [HasShift C ℤ] [HasShift H ℤ] (i : V ⥤ C) (Q : C ⥤ H) [i.CommShift ℤ]
    [Q.CommShift ℤ] [(i ⋙ Q).EssSurj] {F : H ⥤ H} [F.CommShift ℤ] {P : C ⥤ C} [P.CommShift ℤ]
    (c : Q ⋙ F ⟶ P ⋙ Q) (Φ : P ⟶ 𝟭 C) (η : F ⟶ 𝟭 H) (hc : NatTrans.CommShift c ℤ)
    (hΦ : NatTrans.CommShift Φ ℤ)
    (h : ∀ v, η.app (Q.obj (i.obj v)) = c.app (i.obj v) ≫ Q.map (Φ.app (i.obj v))) :
    NatTrans.CommShift η ℤ := by
  have e : Functor.whiskerLeft (i ⋙ Q) η = (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft i
      (c ≫ Functor.whiskerRight Φ Q ≫ (Functor.leftUnitor _).hom) ≫
        (Functor.rightUnitor _).inv := by
    ext v
    simpa using h v
  refine NatTrans.commShift_of_whiskerLeft (i ⋙ Q) η ?_
  rw [e]
  infer_instance

/-- The K-flat complexes on a ringed space reach every object of the derived category. -/
private lemma essSurj_kFlat_comp_Q :
    ((kFlatComplexesOn Z).ι ⋙ DerivedCategory.Q).EssSurj where
  mem_essImage Y := by
    obtain ⟨K, s, hK, -, hs, -⟩ :=
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.exists_kFlatResolution Z
        (DerivedCategory.Q.objPreimage Y)
    have : IsIso (DerivedCategory.Q.map s) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hs
    exact ⟨⟨K, hK⟩, ⟨asIso (DerivedCategory.Q.map s) ≪≫ DerivedCategory.Q.objObjPreimageIso Y⟩⟩

/-- **Stacks 0FPT**: the isomorphism $\mathcal O_Z \otimes^{\mathbf L} L \cong L$ commutes with the
shifts of `L`. -/
theorem commShift_leftUnitTrans :
    letI := derivedTensorCommShift₂Int Z
    NatTrans.CommShift (DerivedTensorProduct.leftUnitTrans (RingedSpace.toRingedSite Z)
      (canonicalDerivedTensorProduct Z.sheaf)) ℤ := by
  let := derivedTensorCommShift₂Int Z
  let := curriedComplexesDerivedTensorCommShift₂Int Z
  let := curriedComplexesTotalCommShift₂Int Z
  have := essSurj_kFlat_comp_Q Z
  have h := derivedToTensorPinnedApp_commShift Z (unitComplex (RingedSpace.toRingedSite Z))
  exact commShift_of_comparison (kFlatComplexesOn Z).ι DerivedCategory.Q
    (derivedToTensorPinnedApp Z (unitComplex (RingedSpace.toRingedSite Z)))
    (leftUnitComplexNatTrans (RingedSpace.toRingedSite Z)) _ h
    (instCommShiftLeftUnitComplexNatTrans (RingedSpace.toRingedSite Z)) fun L ↦ by
      refine (DerivedTensorProduct.leftUnitTrans_app_Q (RingedSpace.toRingedSite Z)
        (canonicalDerivedTensorProduct Z.sheaf) L.obj L.property).trans ?_
      rw [derivedToTensorPinnedApp_app, leftUnitComplexNatTrans_app]
      exact congrArg (· ≫ _) ((canonicalDerivedTensorProduct Z.sheaf).toTensor_eq_comparison
        (unitComplex (RingedSpace.toRingedSite Z)) L.obj _ L.property).symm

end DCAG.Cohomology.DerivedPullbackTensor
