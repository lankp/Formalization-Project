/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedExtensionScalarsCompShift
public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedUnitRetract
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.DerivedRestrictTensorChange
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.TwoSidedTensor

/-!
# The localization morphism for the tensor product over the right action

Let `R → S` be a homomorphism of commutative `k`-algebras, with `R` flat over `k`.  For `P`
in `D(R ⊗[k] R)` let $P_S$ be its derived extension of scalars to `D(S ⊗[k] S)`, which is
$S \otimes^{\mathbf L}_R P \otimes^{\mathbf L}_R S$ if `S` is flat over `k`
(`bimoduleExtendIsoTwoSidedTensor`), and let `M` be a K-flat complex of `R`-modules.  This file
constructs the associativity isomorphism
$$(S \otimes^{\mathbf L}_R P \otimes^{\mathbf L}_R S) \otimes^{\mathbf L}_S (S \otimes_R M) \cong
S \otimes^{\mathbf L}_R P \otimes^{\mathbf L}_R S \otimes^{\mathbf L}_R M$$
of `D(S)` and the localization morphism from
$S \otimes^{\mathbf L}_R (P \otimes^{\mathbf L}_R M)$ to $P_S \otimes^{\mathbf L}_R M$, both natural
in `P`.
If `R → S` is a flat epimorphism, for example a localization, the localization morphism is an
isomorphism for `P = R` and for `P = R[n]`, because $S \otimes_R S \cong S$
([Lan26l, proof of Lemma 5.2]).

## Main definitions

* `DCAG.CompleteIntersection.twoSidedAssociator`: the associativity isomorphism.
* `DCAG.CompleteIntersection.twoSidedLocalization`: the localization morphism.

## Main results

* `DCAG.CompleteIntersection.instIsIsoTwoSidedLocalizationDiagonal`,
  `DCAG.CompleteIntersection.instIsIsoTwoSidedLocalizationDiagonalShift`: the localization
  morphism is an isomorphism for `P = R` and `P = R[n]`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 5.2.
-/

@[expose] public section

open CategoryTheory CochainComplex.ExtendScalars CochainComplex.DerivedExtensionScalars
  DCAG.DerivedExtensionScalarsComp

open RingTheory.TorIndependence (totalDerivedExtensionScalarsAdjunction)
open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (k : Type u) {R : Type u} (S : Type u) [CommRing k] [CommRing R] [CommRing S] [Algebra k R]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S]

set_option quotPrecheck false in
/-- The first inclusion `X → X ⊗[k] Y`. -/
local notation "inl" X:arg Y:arg =>
  (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := X) (B := Y)).toRingHom

set_option quotPrecheck false in
/-- The second inclusion `Y → X ⊗[k] Y`. -/
local notation "inr" X:arg Y:arg =>
  (Algebra.TensorProduct.includeRight (R := k) (A := X) (B := Y)).toRingHom

/-- The homomorphism `R ⊗[k] R → S ⊗[k] R` that extends the left factor is the identity on the right
factor. -/
lemma extendLeft_comp_includeRight :
    (extendLeft k R S R).toRingHom.comp (inr R R) = inr S R := by
  ext
  simp

/-- The homomorphism `S ⊗[k] R → S ⊗[k] S` that extends the right factor is the identity on the left
factor. -/
lemma extendRight_comp_includeLeft :
    (extendRight k R S S).toRingHom.comp (inl S R) = inl S S := by
  ext
  simp

/-- The inclusion of the right factor `R → S ⊗[k] R`, followed by the homomorphism
`S ⊗[k] R → S ⊗[k] S` that extends this factor, is `R → S`, followed by the inclusion of the right
factor `S`. -/
lemma extendRight_comp_includeRight :
    (extendRight k R S S).toRingHom.comp (inr S R) = (inr S S).comp (algebraMap R S) := by
  ext
  simp

/-- The extension of scalars of bimodules along `R ⊗[k] R → S ⊗[k] R → S ⊗[k] S`. -/
def bimoduleExtendCompIso :
    (totalDerivedExtensionScalars.{u, u, u} (extendLeft k R S R).toRingHom).functor ⋙
        (totalDerivedExtensionScalars.{u, u, u} (extendRight k R S S).toRingHom).functor ≅
      bimoduleExtend k R S :=
  derivedExtensionScalarsCompIso' (extendRight_comp_extendLeft k R S)

/-- The isomorphism `bimoduleExtendCompIso` commutes with the shifts. -/
instance instCommShiftBimoduleExtendCompIsoHom :
    NatTrans.CommShift (bimoduleExtendCompIso k (R := R) S).hom ℤ :=
  instCommShiftDerivedExtensionScalarsCompIso'Hom _

section Localization

variable {M : CochainComplex (ModuleCat.{u} R) ℤ} (hM : M.KFlat)

/-- The functor $K \mapsto K \otimes^{\mathbf L}_R M$ from `D(S ⊗[k] S)` to `D(S)`: the right action
of `S` on `K` is restricted to `R`.  An abbreviation, so that the shift of a composite of functors
of derived categories applies. -/
abbrev restrictRightTensor (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    DerivedCategory (ModuleCat.{u} (S ⊗[k] S)) ⥤ DerivedCategory (ModuleCat.{u} S) :=
  (ModuleCat.restrictScalars.{u, u, u} (extendRight k R S S).toRingHom).mapDerivedCategory ⋙
    (algebraTensor k S R).flip.obj (DerivedCategory.Q.obj M)

/-- The isomorphism $K \otimes^{\mathbf L}_R M \cong K \otimes^{\mathbf L}_S (S \otimes_R M)$ of
`D(S)`, natural in `K` in `D(S ⊗[k] S)`. -/
def restrictRightTensorIso :
    restrictRightTensor k S M ≅ (bimoduleTensor k S).flip.obj
      (DerivedCategory.Q.obj ((mapCochainComplex (algebraMap R S)).obj M)) :=
  derivedRestrictTensorChangeRightIso (extendRight_comp_includeLeft k S)
    (extendRight_comp_includeRight k S) hM

/-- The isomorphism `restrictRightTensorIso` commutes with the shifts. -/
instance instCommShiftRestrictRightTensorIsoHom :
    NatTrans.CommShift (restrictRightTensorIso k S hM).hom ℤ :=
  instCommShiftDerivedRestrictTensorChangeRightIsoHom (extendRight_comp_includeLeft k S)
    (extendRight_comp_includeRight k S) hM

/-- **Associativity.** The isomorphism of `D(S)`, natural in `P`, between
$(S \otimes^{\mathbf L}_R P \otimes^{\mathbf L}_R S) \otimes^{\mathbf L}_S (S \otimes_R M)$ and
$S \otimes^{\mathbf L}_R P \otimes^{\mathbf L}_R S \otimes^{\mathbf L}_R M$. -/
def twoSidedAssociator :
    twoSidedTensor k R S ⋙ (bimoduleTensor k S).flip.obj
        (DerivedCategory.Q.obj ((mapCochainComplex (algebraMap R S)).obj M)) ≅
      twoSidedTensor k R S ⋙ restrictRightTensor k S M :=
  Functor.isoWhiskerLeft _ (restrictRightTensorIso k S hM).symm

variable [Module.Flat k R]

/-- The isomorphism $S \otimes^{\mathbf L}_R (P \otimes^{\mathbf L}_R M) \cong
(S \otimes^{\mathbf L}_R P) \otimes^{\mathbf L}_R M$ of `D(S)`, natural in `P`. -/
def extendLeftTensorIso :
    (bimoduleTensor k R).flip.obj (DerivedCategory.Q.obj M) ⋙ derivedExtend R S ≅
      (totalDerivedExtensionScalars.{u, u, u} (extendLeft k R S R).toRingHom).functor ⋙
        (algebraTensor k S R).flip.obj (DerivedCategory.Q.obj M) :=
  derivedExtendRestrictTensorIso (isPushout_extendLeft k R S R).flip
    (extendLeft_comp_includeRight k S) hM (flat_includeLeft k R R)

/-- The isomorphism `extendLeftTensorIso` commutes with the shifts. -/
instance instCommShiftExtendLeftTensorIsoHom :
    NatTrans.CommShift (extendLeftTensorIso k S hM).hom ℤ :=
  instCommShiftDerivedExtendRestrictTensorIsoHom (isPushout_extendLeft k R S R).flip
    (extendLeft_comp_includeRight k S) hM (flat_includeLeft k R R)

variable (R) in
/-- The morphism $X \to X \otimes^{\mathbf L}_R S$ of `D(S ⊗[k] R)`, natural in `X`: the unit of the
extension of scalars along `S ⊗[k] R → S ⊗[k] S`.  An abbreviation, so that the compatibility of the
unit with the shifts applies. -/
abbrev extendRightUnit :
    𝟭 (DerivedCategory (ModuleCat.{u} (S ⊗[k] R))) ⟶
      (totalDerivedExtensionScalars.{u, u, u} (extendRight k R S S).toRingHom).functor ⋙
        (ModuleCat.restrictScalars.{u, u, u} (extendRight k R S S).toRingHom).mapDerivedCategory :=
  (totalDerivedExtensionScalarsAdjunction (extendRight k R S S).toRingHom).unit

/-- **The localization morphism**, natural in `P`, from
$S \otimes^{\mathbf L}_R (P \otimes^{\mathbf L}_R M)$ to $P_S \otimes^{\mathbf L}_R M$ in `D(S)`,
where $P_S$ is the derived extension of scalars of `P` along `R ⊗[k] R → S ⊗[k] S`.  If `S` is flat
over `k`, then $P_S \cong S \otimes^{\mathbf L}_R P \otimes^{\mathbf L}_R S$
(`bimoduleExtendIsoTwoSidedTensor`). -/
def twoSidedLocalization :
    (bimoduleTensor k R).flip.obj (DerivedCategory.Q.obj M) ⋙ derivedExtend R S ⟶
      bimoduleExtend k R S ⋙ restrictRightTensor k S M :=
  (extendLeftTensorIso k S hM).hom ≫
    Functor.whiskerLeft _ ((Functor.leftUnitor _).inv ≫
      Functor.whiskerRight (extendRightUnit k R S) _ ≫ (Functor.associator _ _ _).hom) ≫
      (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (bimoduleExtendCompIso k S).hom (restrictRightTensor k S M)

/-- The localization morphism commutes with the shifts of `P`. -/
instance instCommShiftTwoSidedLocalization :
    NatTrans.CommShift (twoSidedLocalization k S hM) ℤ := by
  dsimp only [twoSidedLocalization]
  infer_instance

end Localization

/-! ### The localization morphism at the diagonal bimodule -/

section Diagonal

/-- The ring `S` is the pushout of `R ⊗[k] R → R` and `R ⊗[k] R → S ⊗[k] R`: this is
$S \otimes_R R \cong S$. -/
lemma isPushout_leftAction :
    IsPushout (CommRingCat.ofHom (Algebra.TensorProduct.lmul' k (S := R)).toRingHom)
      (CommRingCat.ofHom (extendLeft k R S R).toRingHom) (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (leftAction k R S).toRingHom) := by
  have h₁ : CommRingCat.ofHom (inl R R) ≫
      CommRingCat.ofHom (Algebra.TensorProduct.lmul' k (S := R)).toRingHom = 𝟙 _ :=
    CommRingCat.hom_ext (lmul'_comp_includeLeft k R)
  have h₂ : CommRingCat.ofHom (inl S R) ≫ CommRingCat.ofHom (leftAction k R S).toRingHom = 𝟙 _ :=
    CommRingCat.hom_ext (RingHom.ext fun s ↦ by simp)
  refine (IsPushout.of_top (h₁₁ := CommRingCat.ofHom (algebraMap R S))
    (v₁₁ := CommRingCat.ofHom (inl R R)) (v₁₂ := CommRingCat.ofHom (inl S R)) ?_ ?_
      (isPushout_extendLeft k R S R)).flip
  · rw [h₁, h₂]
    exact IsPushout.of_id_snd
  · refine CommRingCat.hom_ext (congrArg AlgHom.toRingHom (show (leftAction k R S).comp
      (extendLeft k R S R) = (IsScalarTower.toAlgHom k R S).comp
        (Algebra.TensorProduct.lmul' k (S := R)) from ?_))
    ext <;> simp

/-- If `S` is flat over `R`, the homomorphism `R ⊗[k] R → S ⊗[k] R` that extends the left factor is
flat. -/
lemma flat_extendLeft [Module.Flat R S] : (extendLeft k R S R).toRingHom.Flat := by
  rw [extendLeft_eq_map]
  exact RingHom.Flat.tensorProductMap (f := IsScalarTower.toAlgHom k R S) (g := AlgHom.id k R)
    (RingHom.flat_algebraMap_iff.mpr inferInstance) (RingHom.Flat.id R)

/-- If `S` is flat over `R`, the homomorphism `S ⊗[k] R → S ⊗[k] S` that extends the right factor is
flat. -/
lemma flat_extendRight [Module.Flat R S] : (extendRight k R S S).toRingHom.Flat := by
  rw [extendRight_eq_map]
  exact RingHom.Flat.tensorProductMap (f := AlgHom.id k S) (g := IsScalarTower.toAlgHom k R S)
    (RingHom.Flat.id S) (RingHom.flat_algebraMap_iff.mpr inferInstance)

variable [Epi (CommRingCat.ofHom (algebraMap R S))]

/-- If `R → S` is an epimorphism of rings, then `S` is the pushout of `S ⊗[k] R → S` and
`S ⊗[k] R → S ⊗[k] S`: this is $S \otimes_R S \cong S$. -/
lemma isPushout_leftAction_extendRight :
    IsPushout (CommRingCat.ofHom (leftAction k R S).toRingHom)
      (CommRingCat.ofHom (extendRight k R S S).toRingHom) (CommRingCat.ofHom (RingHom.id S))
      (CommRingCat.ofHom (Algebra.TensorProduct.lmul' k (S := S)).toRingHom) := by
  refine IsPushout.of_top
    (h₁₁ := CommRingCat.ofHom (Algebra.TensorProduct.lmul' k (S := R)).toRingHom)
    (v₁₁ := CommRingCat.ofHom (extendLeft k R S R).toRingHom)
    (v₁₂ := CommRingCat.ofHom (algebraMap R S)) ?_ ?_ (isPushout_leftAction k S)
  · have h : CommRingCat.ofHom (extendLeft k R S R).toRingHom ≫
        CommRingCat.ofHom (extendRight k R S S).toRingHom =
          CommRingCat.ofHom (tensorSquareMap k R S) :=
      CommRingCat.hom_ext (extendRight_comp_extendLeft k R S)
    rw [h]
    exact isPushout_tensorSquareMap k S
  · refine CommRingCat.hom_ext (congrArg AlgHom.toRingHom (show (AlgHom.id k S).comp
      (leftAction k R S) = (Algebra.TensorProduct.lmul' k (S := S)).comp
        (extendRight k R S S) from ?_))
    ext <;> simp

variable [Module.Flat R S]

/-- The isomorphism $S \otimes^{\mathbf L}_R R \cong S$ of `D(S ⊗[k] R)`. -/
def extendLeftDiagonalIso :
    (totalDerivedExtensionScalars.{u, u, u} (extendLeft k R S R).toRingHom).functor.obj
        (diagonal k R) ≅
      DerivedCategory.Q.obj (retractComplex (leftAction k R S).toRingHom) :=
  haveI := (totalDerivedExtensionScalars.{u, u, u}
    (extendLeft k R S R).toRingHom).isIso_comparison_app_of_flat (flat_extendLeft k S)
      (diagonalComplex k R)
  (asIso ((totalDerivedExtensionScalars.{u, u, u}
      (extendLeft k R S R).toRingHom).comparison.app (diagonalComplex k R)) :) ≪≫
    DerivedCategory.Q.mapIso (extendRetractComplexIso (isPushout_leftAction k S))

/-- The morphism
$S \otimes^{\mathbf L}_R R \to S \otimes^{\mathbf L}_R R \otimes^{\mathbf L}_R S$ is an
isomorphism for a flat epimorphism `R → S`, because $S \otimes_R S \cong S$. -/
private lemma isIso_extendRightUnit_app_diagonal :
    IsIso ((extendRightUnit k R S).app ((totalDerivedExtensionScalars.{u, u, u}
      (extendLeft k R S R).toRingHom).functor.obj (diagonal k R))) :=
  (NatTrans.isIso_app_iff_of_iso _ (extendLeftDiagonalIso k S)).2
    (isIso_unit_app_retractComplex (isPushout_leftAction_extendRight k S) Function.bijective_id
      (flat_extendRight k S))

variable [Module.Flat k R] {M : CochainComplex (ModuleCat.{u} R) ℤ} (hM : M.KFlat)

/-- The localization morphism is an isomorphism for `P = R`, because $S \otimes_R S \cong S$. -/
instance instIsIsoTwoSidedLocalizationDiagonal :
    IsIso ((twoSidedLocalization k S hM).app (diagonal k R)) := by
  have := isIso_extendRightUnit_app_diagonal k (R := R) S
  simp only [twoSidedLocalization, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  infer_instance

/-- The localization morphism is an isomorphism for `P = R[n]`. -/
instance instIsIsoTwoSidedLocalizationDiagonalShift (n : ℤ) :
    IsIso ((twoSidedLocalization k S hM).app ((diagonal k R)⟦n⟧)) := by
  have h := NatTrans.shift_app_comm (twoSidedLocalization k S hM) n (diagonal k R)
  have h₁ : IsIso (((((bimoduleTensor k R).flip.obj (DerivedCategory.Q.obj M) ⋙
      derivedExtend R S).commShiftIso n).hom.app (diagonal k R)) ≫
        ((twoSidedLocalization k S hM).app (diagonal k R))⟦n⟧') := inferInstance
  rw [h] at h₁
  exact (isIso_comp_right_iff _ _).1 h₁

end Diagonal

end DCAG.CompleteIntersection
