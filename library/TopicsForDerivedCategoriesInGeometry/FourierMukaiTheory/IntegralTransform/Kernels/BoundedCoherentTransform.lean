/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Triangulated
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.KernelTriangle
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Linear
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.ShiftedKernel
public import TriangulatedCategories.ObjectPropertyLiftShift

/-!
# Integral transforms on bounded coherent complexes

If an integral transform maps `D^b_coh(Y₁)` to `D^b_coh(Y₂)`, its restriction is a triangulated
functor, and a morphism of kernels induces a transformation of the restrictions that commutes with
the shifts. On `D^b_coh(Y)` the transform with kernel `RΔ_*𝒪_Y⟦n⟧` is the shift by `n`.

## Main definitions

* `DCAG.IntegralTransform.transformDbMap`: the restriction of `Φ_w` to `D^b_coh`, between
  the functors `DCAG.IntegralTransform.transformDb`.
* `DCAG.IntegralTransform.diagShiftDbTrans`: `Φ_{RΔ_*𝒪_Y⟦n⟧} ⟶ shiftFunctor n` on
  `D^b_coh(Y)`; it commutes with the shifts and is invertible for `Y` proper over the base.
* `DCAG.IntegralTransform.diagDbTrans`: the comparison `Φ_{RΔ_*𝒪_Y} ⟶ 𝟭` on `D^b_coh(Y)`.

## References

* [GL26] Lemma 2.25.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
-- The zero morphisms of `D^b_coh` are those of its preadditive structure, as in the lemmas on
-- additive functors.
attribute [-instance] ObjectProperty.instHasZeroMorphismsFullSubcategory
attribute [local instance] shiftFunctorSignedCommShift

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `D^b_coh(X)` is stable under the shifts. As a named instance it enters the shift structure of
`D^b_coh(X)` in the same form in every definition. -/
instance (priority := high) isStableUnderShift_dbCoh (X : AlgebraicSpaces B S hS) :
    (DbCoh X).IsStableUnderShift ℤ :=
  inferInstance

section Restriction

variable {Y₁ Y₂ Z : AlgebraicSpaces B S hS} {g₁ : Y₁ ⟶ Z} {g₂ : Y₂ ⟶ Z}

instance isTriangulated_transformDb {K : D B S hS (pullback g₁ g₂)}
    (hK : preservesDbCoh g₁ g₂ K) : (transformDb hK).IsTriangulated :=
  ObjectProperty.isTriangulated_lift _ _ _

/-- **The restriction of `Φ_w` to `D^b_coh`**, for a morphism of kernels `w`. -/
def transformDbMap {K L : D B S hS (pullback g₁ g₂)} (hK : preservesDbCoh g₁ g₂ K)
    (hL : preservesDbCoh g₁ g₂ L) (w : K ⟶ L) : transformDb hK ⟶ transformDb hL :=
  ((DbCoh Y₂).fullyFaithfulι.whiskeringRight _).preimage ((ObjectProperty.liftCompιIso _ _ _).hom ≫
    Functor.whiskerLeft (DbCoh Y₁).ι (transformOverMap g₁ g₂ w) ≫
      (ObjectProperty.liftCompιIso _ _ _).inv)

/-- For kernels whose transforms map `D^b_coh(Y₁)` to `D^b_coh(Y₂)`, the restriction of `Φ_w` to
`D^b_coh(Y₁)` is, on underlying objects, the transformation `Φ_w : Φ_K ⟶ Φ_L` itself. -/
@[simp]
theorem transformDbMap_app_hom {K L : D B S hS (pullback g₁ g₂)} (hK : preservesDbCoh g₁ g₂ K)
    (hL : preservesDbCoh g₁ g₂ L) (w : K ⟶ L) (A : (DbCoh Y₁).FullSubcategory) :
    ((transformDbMap hK hL w).app A).hom = (transformOverMap g₁ g₂ w).app A.obj :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- For kernels whose transforms map `D^b_coh(Y₁)` to `D^b_coh(Y₂)`, the identity of a kernel
induces the identity of its transform on `D^b_coh`. -/
@[simp]
theorem transformDbMap_id {K : D B S hS (pullback g₁ g₂)} (hK : preservesDbCoh g₁ g₂ K) :
    transformDbMap hK hK (𝟙 K) = 𝟙 _ := by
  ext A
  rw [transformDbMap_app_hom, transformOverMap_id]
  rfl

/-- For kernels whose transforms map `D^b_coh(Y₁)` to `D^b_coh(Y₂)`, the transformations on
`D^b_coh` induced by morphisms of kernels are compatible with composition:
`Φ_w ≫ Φ_{w'} = Φ_{w ≫ w'}`. -/
theorem transformDbMap_comp {K L M : D B S hS (pullback g₁ g₂)} (hK : preservesDbCoh g₁ g₂ K)
    (hL : preservesDbCoh g₁ g₂ L) (hM : preservesDbCoh g₁ g₂ M) (w : K ⟶ L) (w' : L ⟶ M) :
    transformDbMap hK hL w ≫ transformDbMap hL hM w' = transformDbMap hK hM (w ≫ w') := by
  ext A
  rw [transformDbMap_app_hom, transformOverMap_comp]
  exact congr_arg₂ (· ≫ ·) (transformDbMap_app_hom hK hL w A) (transformDbMap_app_hom hL hM w' A)

/-- For kernels whose transforms map `D^b_coh(Y₁)` to `D^b_coh(Y₂)`, the transformation on `D^b_coh`
induced by a morphism of kernels is additive in the morphism. -/
theorem transformDbMap_add {K L : D B S hS (pullback g₁ g₂)} (hK : preservesDbCoh g₁ g₂ K)
    (hL : preservesDbCoh g₁ g₂ L) (w w' : K ⟶ L) :
    transformDbMap hK hL (w + w') = transformDbMap hK hL w + transformDbMap hK hL w' := by
  ext A
  exact (transformDbMap_app_hom hK hL (w + w') A).trans
    ((spanTransformMap_add_app _ _ w w' A.obj).trans (congr_arg₂ (· + ·)
      (transformDbMap_app_hom hK hL w A).symm (transformDbMap_app_hom hK hL w' A).symm))

/-- **The restriction of `Φ_w` to `D^b_coh` commutes with the shifts.** -/
instance commShift_transformDbMap {K L : D B S hS (pullback g₁ g₂)}
    (hK : preservesDbCoh g₁ g₂ K) (hL : preservesDbCoh g₁ g₂ L) (w : K ⟶ L) :
    NatTrans.CommShift (transformDbMap hK hL w) ℤ :=
  ObjectProperty.commShift_preimage_whiskeringRight _

/-- For kernels whose transforms map `D^b_coh(Y₁)` to `D^b_coh(Y₂)`, the zero morphism of kernels
induces the zero transformation on `D^b_coh`. -/
@[simp]
theorem transformDbMap_zero {K L : D B S hS (pullback g₁ g₂)} (hK : preservesDbCoh g₁ g₂ K)
    (hL : preservesDbCoh g₁ g₂ L) : transformDbMap hK hL (0 : K ⟶ L) = 0 := by
  have h := transformDbMap_add hK hL 0 0
  rwa [add_zero, left_eq_add] at h

/-- For kernels whose transforms map `D^b_coh(Y₁)` to `D^b_coh(Y₂)`, the transformation on `D^b_coh`
induced by `-w` is the negative of the one induced by `w`. -/
theorem transformDbMap_neg {K L : D B S hS (pullback g₁ g₂)} (hK : preservesDbCoh g₁ g₂ K)
    (hL : preservesDbCoh g₁ g₂ L) (w : K ⟶ L) :
    transformDbMap hK hL (-w) = -transformDbMap hK hL w := by
  rw [eq_neg_iff_add_eq_zero, ← transformDbMap_add, neg_add_cancel, transformDbMap_zero]

/-- If `Φ_K` and `Φ_L` map `D^b_coh(Y₁)` to `D^b_coh(Y₂)`, so does the transform with kernel
`K ⊞ L`. -/
theorem preservesDbCoh_biprod {K L : D B S hS (pullback g₁ g₂)} (hK : preservesDbCoh g₁ g₂ K)
    (hL : preservesDbCoh g₁ g₂ L) : preservesDbCoh g₁ g₂ (K ⊞ L) := by
  rw [preservesDbCoh_iff] at hK hL ⊢
  intro A hA
  let F := kernelFunctor (pullback.fst g₁ g₂) (pullback.snd g₁ g₂) A
  have : (push (pullback.snd g₁ g₂)).Additive :=
    (pullPushAdj (pullback.snd g₁ g₂)).right_adjoint_additive
  have : F.Additive := inferInstanceAs
    (((tensor _).obj ((pull (pullback.fst g₁ g₂)).obj A) ⋙ push (pullback.snd g₁ g₂)).Additive)
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  have h : DbCoh Y₂ (F.obj K ⊞ F.obj L) :=
    (DbCoh Y₂).ext_of_isTriangulatedClosed₂ _
      (Pretriangulated.binaryBiproductTriangle_distinguished _ _) (hK A hA) (hL A hA)
  exact (DbCoh Y₂).prop_of_iso (F.mapBiprod K L).symm h

/-- **The restriction of the transform with kernel `K ⊞ L` is the direct sum of the restrictions**
of those with kernels `K` and `L`. -/
@[simps]
def transformDbBicone {K L : D B S hS (pullback g₁ g₂)} (hK : preservesDbCoh g₁ g₂ K)
    (hL : preservesDbCoh g₁ g₂ L) : BinaryBicone (transformDb hK) (transformDb hL) where
  pt := transformDb (preservesDbCoh_biprod hK hL)
  fst := transformDbMap _ hK biprod.fst
  snd := transformDbMap _ hL biprod.snd
  inl := transformDbMap hK _ biprod.inl
  inr := transformDbMap hL _ biprod.inr
  inl_fst := by rw [transformDbMap_comp, biprod.inl_fst, transformDbMap_id]
  inl_snd := by rw [transformDbMap_comp, biprod.inl_snd, transformDbMap_zero]
  inr_fst := by rw [transformDbMap_comp, biprod.inr_fst, transformDbMap_zero]
  inr_snd := by rw [transformDbMap_comp, biprod.inr_snd, transformDbMap_id]

section Bicone

variable {K L : D B S hS (pullback g₁ g₂)} (hK : preservesDbCoh g₁ g₂ K)
  (hL : preservesDbCoh g₁ g₂ L)

instance instCommShiftPtTransformDbBicone : (transformDbBicone hK hL).pt.CommShift ℤ :=
  instCommShiftTransformDb (preservesDbCoh_biprod hK hL)

instance isTriangulated_transformDbBicone_pt : (transformDbBicone hK hL).pt.IsTriangulated :=
  isTriangulated_transformDb (preservesDbCoh_biprod hK hL)

instance commShift_transformDbBicone_fst :
    NatTrans.CommShift (transformDbBicone hK hL).fst ℤ :=
  commShift_transformDbMap _ hK biprod.fst

instance commShift_transformDbBicone_snd :
    NatTrans.CommShift (transformDbBicone hK hL).snd ℤ :=
  commShift_transformDbMap _ hL biprod.snd

instance commShift_transformDbBicone_inl :
    NatTrans.CommShift (transformDbBicone hK hL).inl ℤ :=
  commShift_transformDbMap hK _ biprod.inl

instance commShift_transformDbBicone_inr :
    NatTrans.CommShift (transformDbBicone hK hL).inr ℤ :=
  commShift_transformDbMap hL _ biprod.inr

end Bicone

/-- `DCAG.IntegralTransform.transformDbBicone` is a direct sum. -/
def isBilimitTransformDbBicone {K L : D B S hS (pullback g₁ g₂)}
    (hK : preservesDbCoh g₁ g₂ K) (hL : preservesDbCoh g₁ g₂ L) :
    (transformDbBicone hK hL).IsBilimit :=
  have h := preservesDbCoh_biprod hK hL
  have total : transformDbMap h hK biprod.fst ≫ transformDbMap hK h biprod.inl +
      transformDbMap h hL biprod.snd ≫ transformDbMap hL h biprod.inr = 𝟙 (transformDb h) := by
    rw [transformDbMap_comp, transformDbMap_comp, ← transformDbMap_add, biprod.total,
      transformDbMap_id]
  isBinaryBilimitOfTotal _ total

end Restriction

section Diagonal

variable {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S')

/-- The comparison `Φ_{RΔ_*𝒪_Y⟦n⟧} ⟶ shiftFunctor n` on `D^b_coh(Y)`. -/
def diagShiftDbTrans (n : ℤ) (h : preservesDbCoh f f ((diagKernel f)⟦n⟧)) :
    transformDb h ⟶ shiftFunctor (DbCoh Y).FullSubcategory n :=
  ObjectProperty.homOfRestrict _ (diagShiftTrans f n) ((DbCoh Y).ι.commShiftIso n)

/-- The components of `diagShiftDbTrans` are those of `diagShiftTrans`. -/
theorem diagShiftDbTrans_app_hom (n : ℤ) (h : preservesDbCoh f f ((diagKernel f)⟦n⟧))
    (A : (DbCoh Y).FullSubcategory) : ((diagShiftDbTrans f n h).app A).hom =
      (diagShiftTrans f n).app A.obj ≫ ((DbCoh Y).ι.commShiftIso n).inv.app A :=
  ObjectProperty.homOfRestrict_app_hom _ _ _ A

/-- The comparison `Φ_{RΔ_*𝒪_Y⟦n⟧} ⟶ shiftFunctor n` on `D^b_coh(Y)` commutes with the shifts. -/
instance commShift_diagShiftDbTrans (n : ℤ) (h : preservesDbCoh f f ((diagKernel f)⟦n⟧)) :
    NatTrans.CommShift (diagShiftDbTrans f n h) ℤ :=
  have : NatTrans.CommShift ((DbCoh Y).ι.commShiftIso n).hom ℤ :=
    Functor.commShift_commShiftIso_hom (DbCoh Y).ι n
  ObjectProperty.commShift_homOfRestrict _ (diagShiftTrans f n) ((DbCoh Y).ι.commShiftIso n)

/-- The comparison `Φ_{RΔ_*𝒪_Y⟦n⟧} ⟶ shiftFunctor n` on `D^b_coh(Y)` is invertible, if `f` is
proper. -/
theorem isIso_diagShiftDbTrans (hf : IsProperHom f) (n : ℤ)
    (h : preservesDbCoh f f ((diagKernel f)⟦n⟧)) : IsIso (diagShiftDbTrans f n h) :=
  ObjectProperty.isIso_homOfRestrict _ (diagShiftTrans f n) ((DbCoh Y).ι.commShiftIso n)
    fun A hA ↦ isIso_diagShiftTrans_app f hf n (BaseChange.dbCoh_le_dqc A hA)

/-- **The comparison `Φ_{RΔ_*𝒪_Y} ⟶ 𝟭` on `D^b_coh(Y)`** ([GL26, Lemma 2.25]). -/
def diagDbTrans (h : preservesDbCoh f f (diagKernel f)) :
    transformDb h ⟶ 𝟭 (DbCoh Y).FullSubcategory :=
  ObjectProperty.homOfRestrict _ (diagTransLeft f)
    ((DbCoh Y).ι.leftUnitor ≪≫ (DbCoh Y).ι.rightUnitor.symm)

/-- The components of `diagDbTrans` are those of `diagTransLeft`. -/
theorem diagDbTrans_app_hom (h : preservesDbCoh f f (diagKernel f))
    (A : (DbCoh Y).FullSubcategory) :
    ((diagDbTrans f h).app A).hom = (diagTransLeft f).app A.obj :=
  (ObjectProperty.homOfRestrict_app_hom _ _ _ A).trans
    ((congr_arg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _))

/-- The comparison `Φ_{RΔ_*𝒪_Y} ⟶ 𝟭` on `D^b_coh(Y)` commutes with the shifts. -/
instance commShift_diagDbTrans (h : preservesDbCoh f f (diagKernel f)) :
    NatTrans.CommShift (diagDbTrans f h) ℤ :=
  have : NatTrans.CommShift
      ((DbCoh Y).ι.leftUnitor ≪≫ (DbCoh Y).ι.rightUnitor.symm).hom ℤ :=
    inferInstanceAs (NatTrans.CommShift
      ((DbCoh Y).ι.leftUnitor.hom ≫ (DbCoh Y).ι.rightUnitor.inv) ℤ)
  ObjectProperty.commShift_homOfRestrict _ (diagTransLeft f)
    ((DbCoh Y).ι.leftUnitor ≪≫ (DbCoh Y).ι.rightUnitor.symm)

/-- The comparison `Φ_{RΔ_*𝒪_Y} ⟶ 𝟭` on `D^b_coh(Y)` is invertible, if `f` is proper. -/
theorem isIso_diagDbTrans (hf : IsProperHom f) (h : preservesDbCoh f f (diagKernel f)) :
    IsIso (diagDbTrans f h) :=
  ObjectProperty.isIso_homOfRestrict _ (diagTransLeft f)
    ((DbCoh Y).ι.leftUnitor ≪≫ (DbCoh Y).ι.rightUnitor.symm)
    fun A hA ↦ isIso_diagTransLeft_app f hf (BaseChange.dbCoh_le_dqc A hA)

/-- `Φ_{RΔ_*𝒪_Y}` maps `D^b_coh(Y)` to itself, if `f` is proper. -/
theorem preservesDbCoh_diagKernel (hf : IsProperHom f) : preservesDbCoh f f (diagKernel f) := by
  refine preservesDbCoh_iff.2 fun A hA ↦ ?_
  have := isIso_diagTransLeft_app f hf (BaseChange.dbCoh_le_dqc A hA)
  exact (DbCoh Y).prop_of_iso (asIso ((diagTransLeft f).app A)).symm hA

/-- `Φ_{RΔ_*𝒪_Y⟦n⟧}` maps `D^b_coh(Y)` to itself, if `f` is proper. -/
theorem preservesDbCoh_diagKernel_shift (hf : IsProperHom f) (n : ℤ) :
    preservesDbCoh f f ((diagKernel f)⟦n⟧) := by
  refine preservesDbCoh_iff.2 fun A hA ↦ ?_
  have := isIso_diagShiftTrans_app f hf n (BaseChange.dbCoh_le_dqc A hA)
  exact (DbCoh Y).prop_of_iso (asIso ((diagShiftTrans f n).app A)).symm ((DbCoh Y).le_shift n _ hA)

end Diagonal

end DCAG.IntegralTransform
