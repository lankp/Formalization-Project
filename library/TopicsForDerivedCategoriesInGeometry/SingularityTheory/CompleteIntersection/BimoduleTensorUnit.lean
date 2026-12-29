/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.CategoryOfModules.RetractTensor
public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedExtensionScalars
public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedTensorLinear
public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedTensorTotalComplex
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorToTensorCommShift
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBimodule

/-!
# The diagonal bimodule is a unit for the tensor product over the right action

Let `k` be a commutative ring and `R` a commutative `k`-algebra.  The natural isomorphism
`R ⊗ᴸ_R M ≅ M` of [Lan26l, Notation 4.1], where `R` is the diagonal bimodule and `- ⊗ᴸ_R -` is
`DCAG.CompleteIntersection.bimoduleTensor`, is `bimoduleTensorDiagonalIso`, defined with the
canonical morphism of complexes `tensorDiagonalComparison` in
`TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalAction.Defs`.
This file computes it on complexes and
proves that it commutes with the shifts.

## Main results

* `DCAG.CompleteIntersection.bimoduleTensorDiagonalIso_hom_app_Q`: its value on a complex.
* `DCAG.CompleteIntersection.instCommShiftBimoduleTensorDiagonalIsoHom`: it commutes with
  the shifts.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Notation 4.1.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
  CochainComplex.KFlatBifunctor

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

-- the multiplication `R ⊗[k] R → R`
set_option quotPrecheck false in
local notation "μ" => (Algebra.TensorProduct.lmul' k (S := R)).toRingHom

-- the first inclusion `R → R ⊗[k] R`
set_option quotPrecheck false in
local notation "ι₁" =>
  (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := R)).toRingHom

-- the second inclusion `R → R ⊗[k] R`
set_option quotPrecheck false in
local notation "ι₂" => (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom

/-! ### Modules -/

/-- The inclusion of the right factor `R → R ⊗[k] R`, followed by the multiplication, is the
identity of `R`. -/
lemma lmul'_comp_includeRight : (μ).comp ι₂ = RingHom.id R := by
  ext
  simp

/-- The inclusion of the left factor `R → R ⊗[k] R`, followed by the multiplication, is the identity
of `R`. -/
lemma lmul'_comp_includeLeft : (μ).comp ι₁ = RingHom.id R := by
  ext
  simp

/-! ### Complexes -/

instance : NatTrans.CommShift (tensorDiagonalIso k R).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift
    ((canonicalDerivedTensorProductFunctor (R ⊗[k] R)).map
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app (diagonalModule k R)) ≫
    (derivedBifunctorCanonicalTensorIso (R ⊗[k] R)).inv.app _) ℤ)

/-- In degree `i` the inverse of `diagonalComplexTensorIso k R L` is the inclusion of the summand of
bidegree `(0, i)` into the total tensor product of the diagonal bimodule, placed in degree zero,
with `L`. -/
lemma diagonalComplexTensorIso_inv_f (L : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ) (i : ℤ) :
    (diagonalComplexTensorIso k R L).inv.f i =
      CochainComplex.ιMapBifunctor (diagonalComplex k R) L
        (curriedTensor (ModuleCat.{u} (R ⊗[k] R))) 0 i i (zero_add i) :=
  TotalTensorComplex.SingleTensor.singleTensorTermIso_inv (diagonalModule k R) L i

instance : NatTrans.CommShift (diagonalComplexTensorNatIso k R).inv ℤ where
  shift_comm n := by
    refine NatTrans.ext (funext fun L ↦ HomologicalComplex.hom_ext _ _ fun i ↦ ?_)
    simp only [diagonalComplexTensorNatIso, NatIso.ofComponents_inv_app, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, HomologicalComplex.comp_f,
      diagonalComplexTensorIso_inv_f, CochainComplex.shiftFunctor_map_f',
      Functor.mapHomologicalComplex_commShiftIso_hom_app_f]
    refine Eq.trans ?_ (CochainComplex.ι_mapBifunctorShift₂Iso_hom_f (diagonalComplex k R) L
      (curriedTensor (ModuleCat.{u} (R ⊗[k] R))) n 0 i i (zero_add i) (i + n) (i + n) rfl rfl).symm
    simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq, zero_mul,
      Int.negOnePow_zero, one_smul, eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Category.comp_id]
    exact (Category.id_comp _).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _).symm))

instance : NatTrans.CommShift (diagonalComplexTensorNatIso k R).hom ℤ :=
  haveI : NatTrans.CommShift (diagonalComplexTensorNatIso k R).symm.hom ℤ :=
    inferInstanceAs (NatTrans.CommShift (diagonalComplexTensorNatIso k R).inv ℤ)
  NatTrans.CommShift.of_iso_inv (diagonalComplexTensorNatIso k R).symm ℤ

instance : NatTrans.CommShift (tensorDiagonalToTermwise k R) ℤ := by
  have := toTensorSecond_commShift (curriedTensor (ModuleCat.{u} (R ⊗[k] R)))
    (OneSided.exists_kFlat_quasiIso _) (OneSided.exists_kFlatLeft_quasiIso _) (diagonalComplex k R)
  dsimp only [tensorDiagonalToTermwise]
  infer_instance

/-- The isomorphism `ModuleCat.retractTensorComplexIso` commutes with the shifts. -/
instance instCommShiftRetractTensorComplexIsoHom {D S : Type u} [CommRing D] [CommRing S]
    {μ' : D →+* S} {i j : S →+* D}
    (hj : μ'.comp j = RingHom.id S) (hi : μ'.comp i = RingHom.id S) :
    NatTrans.CommShift (ModuleCat.retractTensorComplexIso hj hi (ComplexShape.up ℤ)).hom ℤ := by
  dsimp only [ModuleCat.retractTensorComplexIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

instance : NatTrans.CommShift (restrictTensorDiagonalExtendComplexIso k R).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (ModuleCat.retractTensorComplexIso
    (lmul'_comp_includeRight k R) (lmul'_comp_includeLeft k R) (ComplexShape.up ℤ)).hom ℤ)

/-! ### The unit isomorphism -/

instance : NatTrans.CommShift (tensorDiagonalComparisonExtend k R) ℤ := by
  dsimp only [tensorDiagonalComparisonExtend]
  infer_instance

instance : NatTrans.CommShift (tensorDiagonalComparisonTensor k R) ℤ := by
  dsimp only [tensorDiagonalComparisonTensor]
  infer_instance

instance : NatTrans.CommShift (tensorDiagonalComparison k R) ℤ := by
  dsimp only [tensorDiagonalComparison]
  infer_instance

/-- At the image in the derived category of a complex `M`, the morphism `R ⊗ᴸ_R M ⟶ M` is the
canonical comparison `tensorDiagonalComparison` for `M`. -/
lemma tensorDiagonalHom_app_Q (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (tensorDiagonalHom k R).app (DerivedCategory.Q.obj M) =
      (tensorDiagonalComparison k R).app M := by
  refine (Localization.liftNatTrans_app DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ tensorDiagonal k R) DerivedCategory.Q (tensorDiagonal k R) (𝟭 _)
    (tensorDiagonalComparison k R) M).trans ?_
  simp only [Functor.comp_obj, Functor.id_obj, Localization.Lifting.compLeft_iso, Iso.refl_hom,
    NatTrans.id_app, Localization.Lifting.id_iso, Functor.rightUnitor_inv_app, Category.id_comp]
  exact Category.comp_id _

instance : NatTrans.CommShift (tensorDiagonalHom k R) ℤ := by
  refine Localization.natTrans_commShift_of_whiskerLeft DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) _ ?_
  have h : Functor.whiskerLeft DerivedCategory.Q (tensorDiagonalHom k R) =
      tensorDiagonalComparison k R ≫ (Functor.rightUnitor _).inv := by
    ext M
    rw [Functor.whiskerLeft_app, tensorDiagonalHom_app_Q, NatTrans.comp_app,
      Functor.rightUnitor_inv_app]
    exact (Category.comp_id _).symm
  rw [h]
  infer_instance

/-- At the image in the derived category of a complex `M`, the unit isomorphism `R ⊗ᴸ_R M ≅ M` is
the canonical comparison `tensorDiagonalComparison` for `M`. -/
lemma bimoduleTensorDiagonalIso_hom_app_Q (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (bimoduleTensorDiagonalIso k R).hom.app (DerivedCategory.Q.obj M) =
      (tensorDiagonalComparison k R).app M := by
  rw [bimoduleTensorDiagonalIso, Iso.trans_hom, NatTrans.comp_app, asIso_hom,
    tensorDiagonalHom_app_Q]
  exact Category.id_comp _

/-- The isomorphism `R ⊗ᴸ_R M ≅ M` commutes with the shifts. -/
instance instCommShiftBimoduleTensorDiagonalIsoHom :
    NatTrans.CommShift (bimoduleTensorDiagonalIso k R).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift
    ((bimoduleTensorObjIso k R (diagonal k R)).hom ≫ tensorDiagonalHom k R) ℤ)

end DCAG.CompleteIntersection
