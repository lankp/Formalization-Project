/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.CategoryTheory.Adjunction.Mates
import FourierMukai.IntegralTransform.Kernels.DiagonalSumCounit

/-!
# The comparison `Φ_{RΔ_*𝒪} ⟶ 𝟭` as the counit restricted to the diagonal

For the diagonal `Δ` of `f : Y ⟶ S'`, the comparison `Φ_{RΔ_*𝒪}(A) ⟶ A`, defined by the projection
formula for `Δ` and the identifications of `Rp₂_*RΔ_*` and `LΔ^*Lp₁^*` with the identity, is the map
`diagCounit`: the counit of `Lp₂^* ⊣ Rp₂_*`, restricted to the diagonal, followed by the counit of
`LΔ^* ⊣ RΔ_*`. So the isomorphism `diagCompositeIso` is the one determined by the four equations of
`IsDiagCompositeIso`, in terms of which Example-Claim C.4 and Remark C.5 of [GL26] are stated.

## Main results

* `FourierMukai.IntegralTransform.diagTransLeft_app`,
  `FourierMukai.IntegralTransform.diagShiftTrans_app`: the comparisons for the kernels `RΔ_*𝒪` and
  `RΔ_*𝒪⟦n⟧` are `diagCounit` and `diagShiftCounit`.
* `FourierMukai.IntegralTransform.isDiagCompositeIso_diagCompositeIso`: `diagCompositeIso` satisfies
  the equations of `IsDiagCompositeIso`.
* `FourierMukai.IntegralTransform.diagCompositeIso_hom_comp_counit`: the components of the counit of
  `diagSumAdjunction` on the kernels.

## References

* [GL26] Lemma 2.25 (`lem:funct_on_kernel`), Example-Claim C.4 (`cmp:ex:unit`), Remark C.5
  (`cmp:rem:enhanced`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.IntegralTransform

open FourierMukai.AlgebraicSpace

open FourierMukai.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
-- AxiomMath's sheafification instances in every universe stop the search for the structure on
-- `D^b_coh`; those of the small étale site are preferred.
attribute [local instance 5000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
-- The zero morphisms of `D^b_coh` are those of its preadditive structure, as in the lemmas on
-- additive functors.
attribute [-instance] ObjectProperty.instHasZeroMorphismsFullSubcategory
attribute [local instance] shiftFunctorSignedCommShift

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {S' Y : AlgebraicSpaces B S hS}

/-! ### The comparison for a section of two morphisms -/

section Section

variable {W : AlgebraicSpaces B S hS} (Δ : Y ⟶ W) (p q : W ⟶ Y) (hp : Δ ≫ p = 𝟙 Y)
  (hq : Δ ≫ q = 𝟙 Y)

/-- The identification `Lp^* ⋙ LΔ^* ≅ 𝟭` is the one of AxiomMath's canonical datum. -/
theorem sectionPullIso_eq : sectionPullIso Δ p hp = pullCompPullIso Δ p hp := by
  have h : sectionPullIso Δ p hp = (pullComp B S hS Δ p).symm ≪≫ eqToIso (by rw [hp]) ≪≫
      (canon B S hS).idIso Y := rfl
  have h' : pullCompPullIso Δ p hp =
      (canon B S hS).iso Δ p (𝟙 Y) hp ≪≫ (canon B S hS).idIso Y := rfl
  rw [h, h', canon_iso_eq Δ p (𝟙 Y) hp, pullComp, Iso.symm_symm_eq, Iso.trans_assoc]

private theorem id_comp₁ {C : Type*} [Category* C] {X Y Z W V : C} (a : X ⟶ Y) (b : Y ⟶ Z)
    (c : Z ⟶ W) (d : W ⟶ V) :
    𝟙 X ≫ a ≫ 𝟙 Y ≫ b ≫ c ≫ 𝟙 W ≫ d ≫ 𝟙 V = a ≫ b ≫ c ≫ d := by
  simp

private theorem app_comp {𝒜 𝒲 : Type*} [Category* 𝒜] [Category* 𝒲] {F : 𝒜 ⥤ 𝒜} {P Rd : 𝒜 ⥤ 𝒲}
    {K : 𝒲 ⥤ 𝒲} {L Q : 𝒲 ⥤ 𝒜} (i : F ≅ P ⋙ K ⋙ Q) (t : K ⟶ L ⋙ Rd) (s : Rd ⋙ Q ≅ 𝟭 𝒜)
    (c : P ⋙ L ≅ 𝟭 𝒜) (A : 𝒜) :
    (i.hom ≫ Functor.whiskerLeft P (Functor.whiskerRight t Q) ≫
      (Functor.isoWhiskerLeft P (Functor.associator L Rd Q ≪≫ Functor.isoWhiskerLeft L s ≪≫
        Functor.rightUnitor L) ≪≫ c).hom).app A =
      i.hom.app A ≫ Q.map (t.app (P.obj A)) ≫ s.hom.app (L.obj (P.obj A)) ≫ c.hom.app A := by
  simp


/-- The projection map `- ⊗^L RΔ_*𝒪 ⟶ RΔ_*(LΔ^*(-) ⊗^L 𝒪) ≅ RΔ_*LΔ^*`: `diagKernelTensor`, for any
section `Δ`. -/
def sectionTensor : (tensor W).flip.obj ((push Δ).obj (structureObj Y)) ⟶ pull Δ ⋙ push Δ :=
  projNatLeft Δ (structureObj Y) ≫ Functor.whiskerLeft (pull Δ)
      (Functor.whiskerRight (tensorRightUnitor Y).hom (push Δ) ≫ (Functor.leftUnitor (push Δ)).hom)

/-- The comparison `Rq_*(Lp^*(-) ⊗^L RΔ_*𝒪) ⟶ 𝟭`: `diagTransLeft`, for any section `Δ` of `p` and
`q`. -/
def sectionTransLeft : spanTransform p q ((push Δ).obj (structureObj Y)) ⟶ 𝟭 (D B S hS Y) :=
  (spanTransformIsoComp p q ((push Δ).obj (structureObj Y))).hom ≫
    Functor.whiskerLeft (pull p) (Functor.whiskerRight (sectionTensor Δ) (push q)) ≫
      (Functor.isoWhiskerLeft (pull p) (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (pull Δ) (sectionPushIso Δ q hq) ≪≫ Functor.rightUnitor _) ≪≫
          sectionPullIso Δ p hp).hom

/-- The map `LΔ^*(N ⊗^L RΔ_*𝒪) ≅ LΔ^*N ⊗^L LΔ^*RΔ_*𝒪 ⟶ LΔ^*N ⊗^L 𝒪 ≅ LΔ^*N` given by the counit of
`LΔ^* ⊣ RΔ_*`. -/
def sectionRestrict (N : D B S hS W) :
    (pull Δ).obj (tensorObj N ((push Δ).obj (structureObj Y))) ⟶ (pull Δ).obj N :=
  (smallEtaleDerivedPullbackTensorIso Δ).hom.app (N, (push Δ).obj (structureObj Y)) ≫
    ((tensor Y).obj ((pull Δ).obj N)).map ((pullPushAdj Δ).counit.app (structureObj Y)) ≫
      (tensorRightUnitor Y).hom.app ((pull Δ).obj N)

/-- The projection map is adjoint to `sectionRestrict`. -/
theorem sectionTensor_app (N : D B S hS W) : (sectionTensor Δ).app N =
    (pullPushAdj Δ).unit.app (tensorObj N ((push Δ).obj (structureObj Y))) ≫
      (push Δ).map (sectionRestrict Δ N) := by
  simp only [sectionTensor, projNatLeft, sectionRestrict, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.map_comp, Category.assoc]
  exact id_comp₁ _ _ _ _

/-- **The comparison for a common section `Δ` of `p` and `q` is `sectionCounit`.** -/
theorem sectionTransLeft_app (A : D B S hS Y) :
    (sectionTransLeft Δ p q hp hq).app A = sectionCounit Δ p q hp hq A := by
  have h₁ : (sectionTransLeft Δ p q hp hq).app A = (push q).map ((sectionTensor Δ).app
      ((pull p).obj A)) ≫ (sectionPushIso Δ q hq).hom.app _ ≫ (sectionPullIso Δ p hp).hom.app A :=
    (app_comp _ _ _ _ A).trans ((congr_arg (· ≫ _)
      (spanTransformIsoComp_hom_app p q _ A)).trans (Category.id_comp _))
  have h₂ := Adjunction.map_unit_comp_hom_app_of_conjugateEquiv (pullPushAdj q) (pullPushAdj Δ)
    (sectionPullIso Δ q hq) (sectionPushIso Δ q hq) (conjugateEquiv_sectionPullIso_hom Δ q hq) _
    (sectionRestrict Δ ((pull p).obj A))
  rw [h₁, sectionTensor_app, (reassoc_of% h₂) _, sectionPullIso_eq, sectionPullIso_eq,
    sectionRestrict, Category.assoc, Category.assoc]
  rfl
end Section

/-! ### The comparison for the diagonal -/

section Diagonal

variable (f : Y ⟶ S')

private theorem diagKernelTensor_eq :
    diagKernelTensor f = sectionTensor (W := pullback f f) (pullback.diagonal f) :=
  rfl

private theorem diagEnd_eq : diagEnd f =
    Functor.isoWhiskerLeft (pull (pullback.fst f f)) (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (pull (pullback.diagonal f)) (sectionPushIso (W := pullback f f)
        (pullback.diagonal f) (pullback.snd f f) (pullback.diagonal_snd f)) ≪≫
          Functor.rightUnitor _) ≪≫
      sectionPullIso (W := pullback f f) (pullback.diagonal f) (pullback.fst f f)
        (pullback.diagonal_fst f) := by
  delta diagEnd
  rfl

private theorem diagTransLeft_eq : diagTransLeft f =
    sectionTransLeft (W := pullback f f) (pullback.diagonal f) (pullback.fst f f)
      (pullback.snd f f) (pullback.diagonal_fst f) (pullback.diagonal_snd f) := by
  delta diagTransLeft sectionTransLeft
  rw [diagKernelTensor_eq, diagEnd_eq]
  rfl

/-- **The comparison `Φ_{RΔ_*𝒪}(A) ⟶ A` is `diagCounit`.** -/
theorem diagTransLeft_app (A : D B S hS Y) : (diagTransLeft f).app A = diagCounit f A :=
  (congr_arg (fun t : spanTransform (W := pullback f f) (pullback.fst f f) (pullback.snd f f)
    (diagKernel f) ⟶ 𝟭 (D B S hS Y) ↦ t.app A) (diagTransLeft_eq f)).trans
      (sectionTransLeft_app (W := pullback f f) (pullback.diagonal f) (pullback.fst f f)
        (pullback.snd f f) (pullback.diagonal_fst f) (pullback.diagonal_snd f) A)

/-- **The comparison `Φ_{RΔ_*𝒪⟦n⟧}(A) ⟶ A⟦n⟧` is `diagShiftCounit`.** -/
theorem diagShiftTrans_app (n : ℤ) (A : D B S hS Y) :
    (diagShiftTrans f n).app A = diagShiftCounit f n A := by
  rw [diagShiftCounit, ← diagTransLeft_app]
  exact congr_arg (_ ≫ ·) (Category.comp_id _)
end Diagonal

/-! ### The composite of two transforms -/

section Composite

variable {f : Y ⟶ S'} (hf : IsProperHom f)

/-- The projection of `Φ_{RΔ_*𝒪 ⊕ RΔ_*𝒪⟦n⟧}` to the identity, on underlying objects. -/
theorem diagSumBicone_fst_app_hom (n : ℤ) (A : (DbCoh Y).FullSubcategory) :
    ((diagSumBicone hf n).fst.app A).hom =
      (transformOverMap f f biprod.fst).app A.obj ≫ diagCounit f A.obj := by
  rw [← diagTransLeft_app, ← diagDbIso_hom_app_hom hf]
  exact congr_arg (· ≫ _) (transformDbMap_app_hom _ _ _ A)

/-- The projection of `Φ_{RΔ_*𝒪 ⊕ RΔ_*𝒪⟦n⟧}` to the shift by `n`, on underlying objects. -/
theorem diagSumBicone_snd_app_hom (n : ℤ) (A : (DbCoh Y).FullSubcategory) :
    ((diagSumBicone hf n).snd.app A).hom =
      (transformOverMap f f biprod.snd).app A.obj ≫ diagShiftCounit f n A.obj ≫
        ((DbCoh Y).ι.commShiftIso n).inv.app A := by
  rw [← diagShiftTrans_app, ← diagShiftDbIso_hom_app_hom hf]
  exact congr_arg (· ≫ _) (transformDbMap_app_hom _ _ _ A)

variable {n m : ℤ} (hnm : n + m = 0)

/-- The first projection of `diagCompositeIso`. -/
theorem diagCompositeIso_hom_fst (A : (DbCoh Y).FullSubcategory) :
    (diagCompositeIso hf n m hnm).hom.app A ≫
        (diagSumBicone hf m).fst.app ((transformDb (preservesDbCoh_diagSum hf n)).obj A) =
      (transformDbMap (preservesDbCoh_diagCompositeKernel hf n m) (preservesDbCoh_diagSum hf n)
        biprod.fst).app A := by
  have h := congr_arg (fun t ↦ NatTrans.app t A) (BinaryBicone.isoOfIsBilimit_hom_fst
    (BinaryBicone.IsBilimit.ofIso (isBilimitTransformDbBicone (preservesDbCoh_diagSum hf n)
      (preservesDbCoh_shift_biprod_diagKernel hf m)) (Functor.rightUnitor _).symm
        (diagSumShiftIso hf n m hnm))
    (BinaryBicone.isBilimitWhiskerLeft (transformDb (preservesDbCoh_diagSum hf n))
      (isBilimitDiagSumBicone hf m)))
  exact h.trans (Category.comp_id _)

/-- The second projection of `diagCompositeIso`. -/
theorem diagCompositeIso_hom_snd (A : (DbCoh Y).FullSubcategory) :
    (diagCompositeIso hf n m hnm).hom.app A ≫
        (diagSumBicone hf m).snd.app ((transformDb (preservesDbCoh_diagSum hf n)).obj A) =
      (transformDbMap (preservesDbCoh_diagCompositeKernel hf n m)
        (preservesDbCoh_shift_biprod_diagKernel hf m)
        biprod.snd).app A ≫ (diagSumShiftIso hf n m hnm).hom.app A :=
  congr_arg (fun t ↦ NatTrans.app t A) (BinaryBicone.isoOfIsBilimit_hom_snd
    (BinaryBicone.IsBilimit.ofIso (isBilimitTransformDbBicone (preservesDbCoh_diagSum hf n)
      (preservesDbCoh_shift_biprod_diagKernel hf m)) (Functor.rightUnitor _).symm
        (diagSumShiftIso hf n m hnm))
    (BinaryBicone.isBilimitWhiskerLeft (transformDb (preservesDbCoh_diagSum hf n))
      (isBilimitDiagSumBicone hf m)))

/-- The first projection of `diagSumShiftIso`. -/
theorem diagSumShiftIso_hom_fst (A : (DbCoh Y).FullSubcategory) :
    (diagSumShiftIso hf n m hnm).hom.app A ≫ ((diagSumBicone hf n).fst.app A)⟦m⟧' =
      (transformDbMap (preservesDbCoh_shift_biprod_diagKernel hf m)
        (preservesDbCoh_diagKernel_shift f hf m)
        biprod.fst).app A ≫ (diagShiftDbIso hf m).hom.app A := by
  have h := congr_arg (fun t ↦ NatTrans.app t A) (BinaryBicone.isoOfIsBilimit_hom_fst
    (BinaryBicone.IsBilimit.ofIso (isBilimitTransformDbBicone
      (preservesDbCoh_diagKernel_shift f hf m) (preservesDbCoh_diagKernel f hf))
      (diagShiftDbIso hf m ≪≫ (Functor.leftUnitor _).symm)
      (diagDbIso hf ≪≫ asIso (shiftAdjunction (DbCoh Y).FullSubcategory n m hnm).unit))
    (BinaryBicone.isBilimitWhiskerRight (isBilimitDiagSumBicone hf n)
      (shiftFunctor (DbCoh Y).FullSubcategory m)))
  exact h.trans (congr_arg (_ ≫ ·) (Category.comp_id _))

/-- The second projection of `diagSumShiftIso`. -/
theorem diagSumShiftIso_hom_snd (A : (DbCoh Y).FullSubcategory) :
    (diagSumShiftIso hf n m hnm).hom.app A ≫ ((diagSumBicone hf n).snd.app A)⟦m⟧' =
      (transformDbMap (preservesDbCoh_shift_biprod_diagKernel hf m) (preservesDbCoh_diagKernel f hf)
        biprod.snd).app A ≫ (diagDbIso hf).hom.app A ≫
          (shiftFunctorCompIsoId (DbCoh Y).FullSubcategory n m hnm).inv.app A :=
  congr_arg (fun t ↦ NatTrans.app t A) (BinaryBicone.isoOfIsBilimit_hom_snd
    (BinaryBicone.IsBilimit.ofIso (isBilimitTransformDbBicone
      (preservesDbCoh_diagKernel_shift f hf m) (preservesDbCoh_diagKernel f hf))
      (diagShiftDbIso hf m ≪≫ (Functor.leftUnitor _).symm)
      (diagDbIso hf ≪≫ asIso (shiftAdjunction (DbCoh Y).FullSubcategory n m hnm).unit))
    (BinaryBicone.isBilimitWhiskerRight (isBilimitDiagSumBicone hf n)
      (shiftFunctor (DbCoh Y).FullSubcategory m)))

section Abstract

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] (ι : 𝒞 ⥤ 𝒟)
  [ι.CommShift ℤ] {A A₁ B' : 𝒞} {N M M' Q : 𝒟} {k : N ⟶ M} {x : M ⟶ M'} {y : M' ⟶ (ι.obj A₁)⟦m⟧}
  {σ : B' ⟶ A₁⟦m⟧} {p : N ⟶ ι.obj B'} {q : ι.obj B' ⟶ Q} {w : N ⟶ Q}

private theorem comp_shift_eq (h₂ : k ≫ x ≫ y ≫ (ι.commShiftIso m).inv.app A₁ = p ≫ ι.map σ)
    (hw : w = p ≫ q) {g : A₁ ⟶ A} {a : ι.obj A₁ ⟶ ι.obj A} (e : ι.map g = a)
    {r : Q ⟶ (ι.obj A)⟦m⟧}
    (h₃ : ι.map σ ≫ ι.map (g⟦m⟧') = q ≫ r ≫ (ι.commShiftIso m).inv.app A) :
    k ≫ x ≫ y ≫ a⟦m⟧' = w ≫ r := by
  have h := (ι.commShiftIso m).inv.naturality g
  simp only [Functor.comp_map] at h
  rw [← cancel_mono ((ι.commShiftIso m).inv.app A)]
  simp only [Category.assoc]
  rw [← e, h, reassoc_of% h₂, h₃, hw, Category.assoc]

private theorem comp_shift_comp_eq (h₂ : k ≫ x ≫ y ≫ (ι.commShiftIso m).inv.app A₁ = p ≫ ι.map σ)
    (hw : w = p ≫ q) {g : A₁ ⟶ A⟦n⟧} {b : ι.obj A₁ ⟶ (ι.obj A)⟦n⟧}
    (e : ι.map g = b ≫ (ι.commShiftIso n).inv.app A) {r : Q ⟶ ι.obj A}
    (h₄ : ι.map σ ≫ ι.map (g⟦m⟧') = q ≫ r ≫ ι.map ((shiftFunctorCompIsoId 𝒞 n m hnm).inv.app A)) :
    k ≫ x ≫ y ≫ b⟦m⟧' ≫ (shiftFunctorCompIsoId 𝒟 n m hnm).hom.app (ι.obj A) = w ≫ r := by
  have h := (ι.commShiftIso m).inv.naturality g
  simp only [Functor.comp_map] at h
  have hb : b⟦m⟧' ≫ (shiftFunctorCompIsoId 𝒟 n m hnm).hom.app (ι.obj A) =
      (ι.map g)⟦m⟧' ≫ (ι.commShiftIso m).inv.app (A⟦n⟧) ≫
        ι.map ((shiftFunctorCompIsoId 𝒞 n m hnm).hom.app A) := by
    rw [ι.map_shiftFunctorCompIsoId_hom_app, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc,
      e, Category.assoc, Iso.inv_hom_id_app]
    simp
  rw [hb, reassoc_of% h, reassoc_of% h₂, reassoc_of% h₄, ← ι.map_comp, Iso.inv_hom_id_app, hw,
    Category.assoc]
  simp

end Abstract

variable (A : (DbCoh Y).FullSubcategory)

private theorem diagCompositeIso_hom_app_hom_fst :
    ((diagCompositeIso hf n m hnm).hom.app A).hom ≫ (transformOverMap f f biprod.fst).app
      ((transformOver f f (diagSumKernel f n)).obj A.obj) ≫ diagCounit f _ =
      (transformOverMap f f biprod.fst).app A.obj :=
  (congr_arg (_ ≫ ·) (diagSumBicone_fst_app_hom hf m
    ((transformDb (preservesDbCoh_diagSum hf n)).obj A))).symm.trans
      ((congr_arg (fun t ↦ t.hom) (diagCompositeIso_hom_fst hf hnm A)).trans
        (transformDbMap_app_hom _ _ _ A))

private theorem diagCompositeIso_hom_app_hom_snd :
    ((diagCompositeIso hf n m hnm).hom.app A).hom ≫ (transformOverMap f f biprod.snd).app
      ((transformOver f f (diagSumKernel f n)).obj A.obj) ≫ diagShiftCounit f m _ ≫
      ((DbCoh Y).ι.commShiftIso m).inv.app ((transformDb (preservesDbCoh_diagSum hf n)).obj A) =
      (transformOverMap f f biprod.snd).app A.obj ≫
        (DbCoh Y).ι.map ((diagSumShiftIso hf n m hnm).hom.app A) :=
  (congr_arg (_ ≫ ·) (diagSumBicone_snd_app_hom hf m
    ((transformDb (preservesDbCoh_diagSum hf n)).obj A))).symm.trans
      ((congr_arg (fun t ↦ t.hom) (diagCompositeIso_hom_snd hf hnm A)).trans
        (congr_arg (· ≫ _) (transformDbMap_app_hom _ _ _ A)))

private theorem map_diagSumShiftIso_hom_app_fst :
    (DbCoh Y).ι.map ((diagSumShiftIso hf n m hnm).hom.app A) ≫
      (DbCoh Y).ι.map (((diagSumBicone hf n).fst.app A)⟦m⟧') =
      (transformOverMap f f biprod.fst).app A.obj ≫ diagShiftCounit f m A.obj ≫
        ((DbCoh Y).ι.commShiftIso m).inv.app A := by
  rw [← diagShiftTrans_app]
  exact (congr_arg (fun t ↦ t.hom) (diagSumShiftIso_hom_fst hf hnm A)).trans
    (congr_arg₂ (· ≫ ·) (transformDbMap_app_hom _ _ _ A) (diagShiftDbIso_hom_app_hom hf m A))

private theorem map_diagSumShiftIso_hom_app_snd :
    (DbCoh Y).ι.map ((diagSumShiftIso hf n m hnm).hom.app A) ≫
      (DbCoh Y).ι.map (((diagSumBicone hf n).snd.app A)⟦m⟧') =
      (transformOverMap f f biprod.snd).app A.obj ≫ diagCounit f A.obj ≫
        (DbCoh Y).ι.map ((shiftFunctorCompIsoId (DbCoh Y).FullSubcategory n m hnm).inv.app A) := by
  rw [← diagTransLeft_app]
  exact (congr_arg (fun t ↦ t.hom) (diagSumShiftIso_hom_snd hf hnm A)).trans
    (congr_arg₂ (· ≫ ·) (transformDbMap_app_hom _ _ _ A)
      (congr_arg (· ≫ _) (diagDbIso_hom_app_hom hf A)))

/-- **The isomorphism `diagCompositeIso` is the identification of the composite of the transforms
with kernels `RΔ_*𝒪 ⊕ RΔ_*𝒪⟦n⟧` and `RΔ_*𝒪 ⊕ RΔ_*𝒪⟦m⟧`**, for `n + m = 0`: it satisfies the four
equations of `IsDiagCompositeIso`. -/
theorem isDiagCompositeIso_diagCompositeIso :
    IsDiagCompositeIso f hnm (diagCompositeIso hf n m hnm) := by
  intro A
  have ht {K K' K'' : D B S hS (pullback f f)} (w : K ⟶ K') (w' : K' ⟶ K'') :
      (transformOverMap f f (w ≫ w')).app A.obj =
        (transformOverMap f f w).app A.obj ≫ (transformOverMap f f w').app A.obj := by
    rw [transformOverMap_comp, NatTrans.comp_app]
  have e₂ : (DbCoh Y).ι.map ((diagSumBicone hf n).snd.app A) =
      ((transformOverMap f f biprod.snd).app A.obj ≫ diagShiftCounit f n A.obj) ≫
        ((DbCoh Y).ι.commShiftIso n).inv.app A :=
    (diagSumBicone_snd_app_hom hf n A).trans (Category.assoc _ _ _).symm
  have e₁ : (DbCoh Y).ι.map ((diagSumBicone hf n).fst.app A) =
      (transformOverMap f f biprod.fst).app A.obj ≫ diagCounit f A.obj :=
    diagSumBicone_fst_app_hom hf n A
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ht, Category.assoc]
    exact (reassoc_of% (diagCompositeIso_hom_app_hom_fst hf hnm A)) _
  · rw [ht, Category.assoc]
    exact (reassoc_of% (diagCompositeIso_hom_app_hom_fst hf hnm A)) _
  · exact comp_shift_eq (DbCoh Y).ι (diagCompositeIso_hom_app_hom_snd hf hnm A) (ht _ _) e₁
      (map_diagSumShiftIso_hom_app_fst hf hnm A)
  · exact comp_shift_comp_eq hnm (DbCoh Y).ι (diagCompositeIso_hom_app_hom_snd hf hnm A) (ht _ _)
      e₂ (map_diagSumShiftIso_hom_app_snd hf hnm A)

end Composite

/-! ### The counit of the adjunction in terms of the kernel of the composite -/

section Counit

variable {f : Y ⟶ S'} (hf : IsProperHom f)

/-- The isomorphism `FourierMukai.IntegralTransform.diagSumShiftIso` on the summand with kernel
`RΔ_*𝒪_Y⟦m⟧`. -/
theorem transformDbMap_inl_comp_diagSumShiftIso_hom {n m : ℤ} (hnm : n + m = 0) :
    transformDbMap (preservesDbCoh_diagKernel_shift f hf m)
      (preservesDbCoh_shift_biprod_diagKernel hf m)
        biprod.inl ≫ (diagSumShiftIso hf n m hnm).hom =
      ((diagShiftDbIso hf m).hom ≫ (Functor.leftUnitor _).inv) ≫
        Functor.whiskerRight (diagSumBicone hf n).inl (shiftFunctor (DbCoh Y).FullSubcategory m) :=
  (Iso.inv_comp_eq (diagShiftDbIso hf m ≪≫ (Functor.leftUnitor _).symm)).1
    ((Category.assoc _ _ _).symm.trans (BinaryBicone.inl_isoOfIsBilimit_hom
      (BinaryBicone.IsBilimit.ofIso (isBilimitTransformDbBicone
        (preservesDbCoh_diagKernel_shift f hf m) (preservesDbCoh_diagKernel f hf))
        (diagShiftDbIso hf m ≪≫ (Functor.leftUnitor _).symm)
        (diagDbIso hf ≪≫ asIso (shiftAdjunction (DbCoh Y).FullSubcategory n m hnm).unit))
      (BinaryBicone.isBilimitWhiskerRight (isBilimitDiagSumBicone hf n)
        (shiftFunctor (DbCoh Y).FullSubcategory m))))

private theorem transformDbMap_comp_app {K L M : D B S hS (pullback f f)}
    (hK : preservesDbCoh f f K) (hL : preservesDbCoh f f L) (hM : preservesDbCoh f f M)
    (a : K ⟶ L) (b : L ⟶ M) (A : (DbCoh Y).FullSubcategory) :
    (transformDbMap hK hM (a ≫ b)).app A =
      (transformDbMap hK hL a).app A ≫ (transformDbMap hL hM b).app A :=
  congr_arg (fun t ↦ NatTrans.app t A) (transformDbMap_comp (hL := hL) ..).symm

/-- The composite of four morphisms, the middle two of which are computed. -/
private theorem comp_comp_eq {C : Type*} [Category* C] {W X₁ X₂ X₃ Z V : C} {t : W ⟶ X₂}
    {a : W ⟶ X₁} {b : X₁ ⟶ X₂} (ht : t = a ≫ b) {i : X₂ ⟶ X₃} {c : X₁ ⟶ X₃} (hb : b ≫ i = c)
    {e : X₃ ⟶ Z} {d : W ⟶ V} {g : V ⟶ X₃} (hc : a ≫ c = d ≫ g) {r : V ⟶ Z} (hr : g ≫ e = r) :
    t ≫ i ≫ e = d ≫ r := by
  rw [ht, ← hr, ← Category.assoc d, ← hc, ← hb]
  simp only [Category.assoc]

variable (A : (DbCoh Y).FullSubcategory)

private theorem compositeIso_inl :
    (transformDbMap (preservesDbCoh_diagSum hf (-1))
        (preservesDbCoh_diagCompositeKernel hf (-1) 1) biprod.inl).app A ≫
          (diagCompositeIso hf (-1) 1 (by simp)).hom.app A =
        (diagSumBicone hf 1).inl.app ((transformDb (preservesDbCoh_diagSum hf (-1))).obj A) :=
  (congr_arg (fun t ↦ NatTrans.app t A)
    (transformDbMap_inl_comp_diagCompositeIso_hom hf (-1) 1 (by simp))).trans
      (Category.id_comp _)

private theorem compositeIso_inr :
    (transformDbMap (preservesDbCoh_shift_biprod_diagKernel hf 1)
        (preservesDbCoh_diagCompositeKernel hf (-1) 1) biprod.inr).app A ≫
          (diagCompositeIso hf (-1) 1 (by simp)).hom.app A =
        (diagSumShiftIso hf (-1) 1 (by simp)).hom.app A ≫
          (diagSumBicone hf 1).inr.app ((transformDb (preservesDbCoh_diagSum hf (-1))).obj A) :=
  congr_arg (fun t ↦ NatTrans.app t A)
    (transformDbMap_inr_comp_diagCompositeIso_hom hf (-1) 1 (by simp))

private theorem kernel_inl :
    (transformDbMap (preservesDbCoh_diagKernel f hf) (preservesDbCoh_diagSum hf (-1))
        biprod.inl).app A = (diagDbIso hf).hom.app A ≫ (diagSumBicone hf (-1)).inl.app A :=
  congr_arg (fun t ↦ NatTrans.app t A) (Iso.hom_inv_id_assoc (diagDbIso hf) _).symm

private theorem kernel_inr :
    (transformDbMap (preservesDbCoh_diagKernel_shift f hf (-1))
        (preservesDbCoh_diagSum hf (-1)) biprod.inr).app A =
          (diagShiftDbIso hf (-1)).hom.app A ≫ (diagSumBicone hf (-1)).inr.app A :=
  congr_arg (fun t ↦ NatTrans.app t A) (diagShiftDbIso_hom_comp_inr hf (-1)).symm

private theorem shiftIso_inl :
    (transformDbMap (preservesDbCoh_diagKernel_shift f hf 1)
        (preservesDbCoh_shift_biprod_diagKernel hf 1) biprod.inl).app A ≫
          (diagSumShiftIso hf (-1) 1 (by simp)).hom.app A =
        (diagShiftDbIso hf 1).hom.app A ≫ ((diagSumBicone hf (-1)).inl.app A)⟦(1 : ℤ)⟧' :=
  (congr_arg (fun t ↦ NatTrans.app t A)
    (transformDbMap_inl_comp_diagSumShiftIso_hom hf (n := -1) (m := 1) (by simp))).trans
      (congr_arg (· ≫ _) (Category.comp_id _))

private theorem shiftIso_inr :
    (transformDbMap (preservesDbCoh_diagKernel f hf)
        (preservesDbCoh_shift_biprod_diagKernel hf 1) biprod.inr).app A ≫
          (diagSumShiftIso hf (-1) 1 (by simp)).hom.app A =
        ((diagDbIso hf).hom.app A ≫ (shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by simp)).inv.app A) ≫
          ((diagSumBicone hf (-1)).inr.app A)⟦(1 : ℤ)⟧' :=
  congr_arg (fun t ↦ NatTrans.app t A)
    (transformDbMap_inr_comp_diagSumShiftIso_hom hf (-1) 1 (by simp))

variable (ζ : 𝟭 (DbCoh Y).FullSubcategory ⟶ shiftFunctor (DbCoh Y).FullSubcategory (1 : ℤ))

/-- **The components of the counit of the adjunction defined by `ζ`, on the kernels**: under
`diagCompositeIso` and the identifications of the transforms with kernels `RΔ_*𝒪_Y` and
`RΔ_*𝒪_Y⟦±1⟧` with `𝟭` and `[±1]`, the counit is `(1, -ζ, 0, 1)` on
`RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦-1⟧ ⊕ RΔ_*𝒪_Y⟦1⟧ ⊕ RΔ_*𝒪_Y`. -/
theorem diagCompositeIso_hom_comp_counit :
    letI ε := (diagCompositeIso hf (-1) 1 (by simp)).hom.app A ≫
      (diagSumAdjunction hf ζ).counit.app A
    letI hM := preservesDbCoh_diagCompositeKernel hf (-1) 1
    (transformDbMap (preservesDbCoh_diagKernel f hf) hM (biprod.inl ≫ biprod.inl)).app A ≫ ε =
        (diagDbIso hf).hom.app A ∧
      (transformDbMap (preservesDbCoh_diagKernel_shift f hf (-1)) hM
        (biprod.inr ≫ biprod.inl)).app A ≫ ε =
          -((diagShiftDbIso hf (-1)).hom.app A ≫ ζ.app (A⟦(-1 : ℤ)⟧) ≫
            (shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by simp)).hom.app A) ∧
      (transformDbMap (preservesDbCoh_diagKernel_shift f hf 1) hM
        (biprod.inl ≫ biprod.inr)).app A ≫ ε = 0 ∧
      (transformDbMap (preservesDbCoh_diagKernel f hf) hM (biprod.inr ≫ biprod.inr)).app A ≫ ε =
        (diagDbIso hf).hom.app A := by
  obtain ⟨c₁, c₂, c₃, c₄⟩ := diagSumAdjunction_counit_components hf ζ A
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (comp_comp_eq (transformDbMap_comp_app _ (preservesDbCoh_diagSum hf (-1)) _ _ _ A)
      (compositeIso_inl hf A)
      ((congr_arg (· ≫ _) (kernel_inl hf A)).trans (Category.assoc _ _ _))
      ((Category.assoc _ _ _).trans c₁)).trans (Category.comp_id _)
  · refine (comp_comp_eq (transformDbMap_comp_app _ (preservesDbCoh_diagSum hf (-1)) _ _ _ A)
      (compositeIso_inl hf A)
      ((congr_arg (· ≫ _) (kernel_inr hf A)).trans (Category.assoc _ _ _))
      ((Category.assoc _ _ _).trans c₂)).trans (Preadditive.comp_neg _ _)
  · refine (comp_comp_eq (transformDbMap_comp_app _ (preservesDbCoh_shift_biprod_diagKernel hf 1) _
    _ _ A)
      (compositeIso_inr hf A)
      ((Category.assoc _ _ _).symm.trans ((congr_arg (· ≫ _) (shiftIso_inl hf A)).trans
        (Category.assoc _ _ _)))
      ((Category.assoc _ _ _).trans c₃)).trans comp_zero
  · refine (comp_comp_eq (transformDbMap_comp_app _ (preservesDbCoh_shift_biprod_diagKernel hf 1) _
    _ _ A)
      (compositeIso_inr hf A)
      ((Category.assoc _ _ _).symm.trans ((congr_arg (· ≫ _) (shiftIso_inr hf A)).trans
        (Category.assoc _ _ _)))
      ((Category.assoc _ _ _).trans c₄)).trans ?_
    exact (Category.assoc _ _ _).trans ((congr_arg (_ ≫ ·)
      (Iso.inv_hom_id_app (shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by simp)) A)).trans
        (Category.comp_id _))

end Counit

end FourierMukai.IntegralTransform
