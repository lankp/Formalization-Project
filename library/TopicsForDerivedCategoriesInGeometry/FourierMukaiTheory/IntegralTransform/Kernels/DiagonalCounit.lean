/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.DiagonalSumCounit
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced.Basic

/-!
# The comparison `Φ_{RΔ_*𝒪} ⟶ 𝟭` as the counit restricted to the diagonal

For the diagonal `Δ` of `f : Y ⟶ S'`, the comparison `Φ_{RΔ_*𝒪}(A) ⟶ A`, defined by the projection
formula for `Δ` and the identifications of `Rp₂_*RΔ_*` and `LΔ^*Lp₁^*` with the identity, is the map
`diagCounit`: the counit of `Lp₂^* ⊣ Rp₂_*`, restricted to the diagonal, followed by the counit of
`LΔ^* ⊣ RΔ_*`. So the isomorphism `diagCompositeIso` is the one determined by the four equations of
`IsDiagCompositeIso`.  With it one compares the unit and the counit of an adjunction between
integral transforms with 2-morphisms induced by morphisms of kernels: they need not be induced
([GL26, Example-Claim C.4 and Remark C.5]).

## Main results

* `DCAG.IntegralTransform.isDiagCompositeIso_diagCompositeIso`: `diagCompositeIso` satisfies
  the equations of `IsDiagCompositeIso`.
* `DCAG.IntegralTransform.diagCompositeIso_hom_comp_counit`: the components of the counit of
  `diagSumAdjunction` on the kernels.

## References

* [GL26] Lemma 2.25 (`lem:funct_on_kernel`), Example-Claim C.4 (`cmp:ex:unit`), Remark C.5
  (`cmp:rem:enhanced`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

open DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
-- The zero morphisms of `D^b_coh` are those of its preadditive structure, as in the lemmas on
-- additive functors.
attribute [-instance] ObjectProperty.instHasZeroMorphismsFullSubcategory
attribute [local instance] shiftFunctorSignedCommShift

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {S' Y : AlgebraicSpaces B S hS}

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
  refine (isDiagCompositeIso_iff hnm _).2 fun A ↦ ?_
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

/-- The isomorphism `DCAG.IntegralTransform.diagSumShiftIso` on the summand with kernel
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

end DCAG.IntegralTransform
