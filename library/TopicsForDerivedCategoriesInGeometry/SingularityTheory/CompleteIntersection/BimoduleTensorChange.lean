/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.Functors.LiftNatTrans
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensorChange
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.BimoduleTensorShift
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeSquareMap

/-!
# Change of rings for the tensor product over the right action

Let `S → R` be a homomorphism of commutative `k`-algebras.  For `P` in `D(R ⊗[k] R)` and a K-flat
complex `M` of `S`-modules there is an isomorphism
$P \otimes^{\mathbf L}_S M \cong P \otimes^{\mathbf L}_R (R \otimes_S M)$ of `D(S)`, natural in `P`
and compatible with shifts ([Lan26l, proof of Lemma 4.6]).  On the left `P` is regarded as an
`S`-bimodule by restriction of scalars.

## Main definitions

* `DCAG.CompleteIntersection.bimoduleTensorChangeIso`: the isomorphism.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 4.6.
-/

@[expose] public section

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open CochainComplex.ExtendScalars

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {k S R : Type u} [CommRing k] [CommRing S] [CommRing R] [Algebra k S] [Algebra k R]
  [Algebra S R] [IsScalarTower k S R]

variable (k S R) in
/-- For a homomorphism `S → R` of `k`-algebras, the homomorphisms from `S` to `R ⊗[k] R` through the
left factor of `S ⊗[k] S` and through the left factor `R` agree. -/
lemma tensorMap_comp_includeLeft :
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k S R)
        (IsScalarTower.toAlgHom k S R)).toRingHom.comp
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := S) (B := S)).toRingHom =
    (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := R)).toRingHom.comp
      (algebraMap S R) := by
  ext
  simp

variable (k S R) in
/-- For a homomorphism `S → R` of `k`-algebras, the homomorphisms from `S` to `R ⊗[k] R` through the
right factor of `S ⊗[k] S` and through the right factor `R` agree. -/
lemma tensorMap_comp_includeRight :
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k S R)
        (IsScalarTower.toAlgHom k S R)).toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := k) (A := S) (B := S)).toRingHom =
    (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom.comp
      (algebraMap S R) := by
  ext
  simp

/-- For a complex `K` of `R ⊗[k] R`-modules and a complex `M` of `S`-modules, the isomorphism
`K ⊗_S M ≅ K ⊗_R (R ⊗_S M)` of complexes of `S`-modules, natural in `K`. -/
def bimoduleTensorComplexChangeIso (M : CochainComplex (ModuleCat.{u} S) ℤ) :
    (tensorRestrict k S R).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        restrictTensorFunctor
          (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := S) (B := S)).toRingHom
          (Algebra.TensorProduct.includeRight (R := k) (A := S) (B := S)).toRingHom M ≅
      restrictTensorFunctor
          (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := R)).toRingHom
          (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom
            ((mapCochainComplex (algebraMap S R)).obj M) ⋙
        (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapHomologicalComplex
          (ComplexShape.up ℤ) :=
  restrictTensorChangeNatIso (tensorMap_comp_includeLeft k S R)
    (tensorMap_comp_includeRight k S R) M

instance (M : CochainComplex (ModuleCat.{u} S) ℤ) :
    NatTrans.CommShift (bimoduleTensorComplexChangeIso (k := k) (R := R) M).hom ℤ :=
  instCommShiftRestrictTensorChangeNatIsoHom (tensorMap_comp_includeLeft k S R)
    (tensorMap_comp_includeRight k S R) M

/-- The isomorphism `bimoduleTensorComplexChangeIso M` at a complex `K` of `R ⊗[k] R`-modules is the
isomorphism `restrictTensorChangeIso` for the inclusions of the two factors. -/
lemma bimoduleTensorComplexChangeIso_hom_app (M : CochainComplex (ModuleCat.{u} S) ℤ)
    (K : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ) :
    (bimoduleTensorComplexChangeIso M).hom.app K =
      (restrictTensorChangeIso (tensorMap_comp_includeLeft k S R)
        (tensorMap_comp_includeRight k S R) K M).hom :=
  rfl

variable {M : CochainComplex (ModuleCat.{u} S) ℤ} (hM : M.KFlat)

variable (k R) in
/-- The first step of `bimoduleTensorChangeIso`: the source is computed by a complex. -/
def bimoduleTensorChangeSourceIso :
    DerivedCategory.Q ⋙ (tensorRestrict k S R).mapDerivedCategory ⋙
        (bimoduleTensor k S).flip.obj (DerivedCategory.Q.obj M) ≅
      ((tensorRestrict k S R).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        restrictTensorFunctor
          (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := S) (B := S)).toRingHom
          (Algebra.TensorProduct.includeRight (R := k) (A := S) (B := S)).toRingHom M) ⋙
        DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (tensorRestrict k S R).mapDerivedCategoryFactors _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (bimoduleTensorComplexNatIso k hM) ≪≫ (Functor.associator _ _ _).symm

instance : NatTrans.CommShift (bimoduleTensorChangeSourceIso k R hM).hom ℤ := by
  dsimp only [bimoduleTensorChangeSourceIso, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

variable (k R) in
/-- The last step of `bimoduleTensorChangeIso`: the target is computed by a complex. -/
def bimoduleTensorChangeTargetIso :
    DerivedCategory.Q ⋙ (bimoduleTensor k R).flip.obj
          (DerivedCategory.Q.obj ((mapCochainComplex (algebraMap S R)).obj M)) ⋙
        (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory ≅
      (restrictTensorFunctor
          (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := R)).toRingHom
          (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom
            ((mapCochainComplex (algebraMap S R)).obj M) ⋙
        (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapHomologicalComplex
          (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (bimoduleTensorComplexNatIso k
      (M := (mapCochainComplex (algebraMap S R)).obj M)
        (kFlat_baseChange (algebraMap S R) M hM)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm

instance : NatTrans.CommShift (bimoduleTensorChangeTargetIso k R hM).hom ℤ := by
  have : NatTrans.CommShift (bimoduleTensorComplexNatIso k
      (M := (mapCochainComplex (algebraMap S R)).obj M)
        (kFlat_baseChange (algebraMap S R) M hM)).hom ℤ :=
    instCommShiftBimoduleTensorComplexNatIsoHom (kFlat_baseChange (algebraMap S R) M hM)
  dsimp only [bimoduleTensorChangeTargetIso, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

instance : NatTrans.CommShift (bimoduleTensorChangeTargetIso k R hM).inv ℤ :=
  NatTrans.CommShift.of_iso_inv (bimoduleTensorChangeTargetIso k R hM) ℤ

variable (k R) in
/-- For a K-flat complex `M` of `S`-modules, the isomorphism
$P \otimes^{\mathbf L}_S M \cong P \otimes^{\mathbf L}_R (R \otimes_S M)$ of `D(S)`, natural in
`P` in `D(R ⊗[k] R)`; on the left `P` is regarded as an `S`-bimodule. -/
def bimoduleTensorChangeIso :
    (tensorRestrict k S R).mapDerivedCategory ⋙
        (bimoduleTensor k S).flip.obj (DerivedCategory.Q.obj M) ≅
      (bimoduleTensor k R).flip.obj
          (DerivedCategory.Q.obj ((mapCochainComplex (algebraMap S R)).obj M)) ⋙
        (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory :=
  DerivedCategory.liftNatIso (bimoduleTensorChangeSourceIso k R hM ≪≫
    Functor.isoWhiskerRight (bimoduleTensorComplexChangeIso M) DerivedCategory.Q ≪≫
      (bimoduleTensorChangeTargetIso k R hM).symm)

/-- The isomorphism
$P \otimes^{\mathbf L}_S M \cong P \otimes^{\mathbf L}_R (R \otimes_S M)$ commutes with the
shifts of `P`. -/
instance : NatTrans.CommShift (bimoduleTensorChangeIso k R hM).hom ℤ := by
  have : NatTrans.CommShift (bimoduleTensorChangeSourceIso k R hM ≪≫
      Functor.isoWhiskerRight (bimoduleTensorComplexChangeIso M) DerivedCategory.Q ≪≫
        (bimoduleTensorChangeTargetIso k R hM).symm).hom ℤ := by
    simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom]
    infer_instance
  exact DerivedCategory.instCommShiftLiftNatTrans (bimoduleTensorChangeSourceIso k R hM ≪≫
      Functor.isoWhiskerRight (bimoduleTensorComplexChangeIso M) DerivedCategory.Q ≪≫
        (bimoduleTensorChangeTargetIso k R hM).symm).hom

end DCAG.CompleteIntersection
