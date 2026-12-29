/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.DiagonalCounit
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.NonInducedUnit

/-!
# Transformations induced by morphisms of kernels, in the derived category

A transformation between endofunctors of `D^b_coh(Y)` is induced by a morphism of kernels if it is
`Φ_w` under the identifications of `𝟭` with `Φ_{RΔ_*𝒪}`, of `[n]` with `Φ_{RΔ_*𝒪⟦n⟧}` and of the
composite of two transforms with the transform of a sum of four kernels.  This file writes these
conditions as equations between morphisms of `D(Y)`, with the maps `diagCounit` and
`diagShiftCounit` in place of the identifications.

## Main results

* `DCAG.IntegralTransform.eq_diagDbIso_inv_comp_iff`,
  `DCAG.IntegralTransform.eq_inv_comp_diagDbIso_hom_iff`,
  `DCAG.IntegralTransform.natTrans_shift_one_eq_iff`: the conditions for a unit, for a
  counit and for a transformation `𝟭 ⟶ [1]`.
* `DCAG.IntegralTransform.diagSumAdjunction_counit_components_hom`: the components of the
  counit of the adjunction defined by a transformation `𝟭 ⟶ [1]`.
* `DCAG.IntegralTransform.exists_natTrans_shift_one_ne_of_isCurve`: for a smooth proper
  curve there is a transformation `𝟭 ⟶ [1]` not induced by a morphism of kernels.

## References

* [GL26] Example-Claim C.4 (`cmp:ex:unit`), Remark C.5 (`cmp:rem:enhanced`).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {S' Y : AlgebraicSpaces B S hS} {f : Y ⟶ S'} (hf : IsProperHom f)

/-- Transformations of functors to `D^b_coh(Y)` are equal if they agree in `D(Y)`. -/
private theorem natTrans_ext {C : Type*} [Category* C] {F G : C ⥤ (DbCoh Y).FullSubcategory}
    {α β : F ⟶ G} (h : ∀ A, (α.app A).hom = (β.app A).hom) : α = β :=
  NatTrans.ext (funext fun A ↦ ObjectProperty.hom_ext _ (h A))

/-- The isomorphism `diagDbIso` of `Φ_{RΔ_*𝒪}` with `𝟭` is the map `diagCounit`. -/
theorem diagDbIso_hom_app_hom_eq (A : (DbCoh Y).FullSubcategory) :
    ((diagDbIso hf).hom.app A).hom = diagCounit f A.obj :=
  (diagDbIso_hom_app_hom hf A).trans (diagTransLeft_app f A.obj)

/-- The isomorphism `diagShiftDbIso` of `Φ_{RΔ_*𝒪⟦n⟧}` with `[n]` is the map `diagShiftCounit`. -/
theorem diagShiftDbIso_hom_app_hom_eq (n : ℤ) (A : (DbCoh Y).FullSubcategory) :
    ((diagShiftDbIso hf n).hom.app A).hom =
      diagShiftCounit f n A.obj ≫ ((DbCoh Y).ι.commShiftIso n).inv.app A :=
  (diagShiftDbIso_hom_app_hom hf n A).trans
    (congr_arg (· ≫ _) (diagShiftTrans_app f n A.obj))

/-- A transformation of `𝟭` is `diagDbIso⁻¹ ≫ Φ_u ≫ κ` if and only if it is so in `D(Y)`. -/
theorem eq_diagDbIso_inv_comp_iff {G : (DbCoh Y).FullSubcategory ⥤ (DbCoh Y).FullSubcategory}
    {N : D B S hS (Limits.pullback f f)} (hN : preservesDbCoh f f N) (α : 𝟭 _ ⟶ G)
    (κ : transformDb hN ⟶ G) (u : diagKernel f ⟶ N) :
    α = (diagDbIso hf).inv ≫ transformDbMap (preservesDbCoh_diagKernel f hf) hN u ≫ κ ↔
      ∀ A, diagCounit f A.obj ≫ (α.app A).hom =
        (transformOverMap f f u).app A.obj ≫ (κ.app A).hom := by
  rw [Iso.eq_inv_comp]
  refine ⟨fun h A ↦ ?_, fun h ↦ natTrans_ext fun A ↦ ?_⟩
  · exact (congr_arg (· ≫ _) (diagDbIso_hom_app_hom_eq hf A)).symm.trans
      ((congr_arg (fun t : transformDb (preservesDbCoh_diagKernel f hf) ⟶ G ↦
        (t.app A).hom) h).trans (congr_arg (· ≫ _) (transformDbMap_app_hom _ _ u A)))
  · exact (congr_arg (· ≫ _) (diagDbIso_hom_app_hom_eq hf A)).trans
      ((h A).trans (congr_arg (· ≫ _) (transformDbMap_app_hom _ _ u A)).symm)

/-- A transformation of the composite is `κ⁻¹ ≫ Φ_v ≫ diagDbIso` if and only if it is so in
`D(Y)`. -/
theorem eq_inv_comp_diagDbIso_hom_iff {G : (DbCoh Y).FullSubcategory ⥤ (DbCoh Y).FullSubcategory}
    {N : D B S hS (Limits.pullback f f)} (hN : preservesDbCoh f f N)
    (κ : transformDb hN ≅ G) (β : G ⟶ 𝟭 _) (v : N ⟶ diagKernel f) :
    β = κ.inv ≫ transformDbMap hN (preservesDbCoh_diagKernel f hf) v ≫ (diagDbIso hf).hom ↔
      ∀ A, (κ.hom.app A).hom ≫ (β.app A).hom =
        (transformOverMap f f v).app A.obj ≫ diagCounit f A.obj := by
  rw [Iso.eq_inv_comp]
  refine ⟨fun h A ↦ ?_, fun h ↦ natTrans_ext fun A ↦ ?_⟩
  · exact (congr_arg (fun t : transformDb hN ⟶ 𝟭 _ ↦ (t.app A).hom) h).trans
      (congr_arg₂ (· ≫ ·) (transformDbMap_app_hom _ _ v A) (diagDbIso_hom_app_hom_eq hf A))
  · exact (h A).trans
      (congr_arg₂ (· ≫ ·) (transformDbMap_app_hom _ _ v A) (diagDbIso_hom_app_hom_eq hf A)).symm

variable {ζ : 𝟭 (DbCoh Y).FullSubcategory ⟶ shiftFunctor (DbCoh Y).FullSubcategory (1 : ℤ)}

/-- `ζ : 𝟭 ⟶ [1]` is induced by `w` if and only if it is so in `D(Y)`. -/
theorem natTrans_shift_one_eq_iff (w : diagKernel f ⟶ (diagKernel f)⟦(1 : ℤ)⟧) :
    ζ = (diagDbIso hf).inv ≫ transformDbMap (preservesDbCoh_diagKernel f hf)
        (preservesDbCoh_diagKernel_shift f hf 1) w ≫ (diagShiftDbIso hf 1).hom ↔
      ∀ A, diagCounit f A.obj ≫ (ζ.app A).hom =
        (transformOverMap f f w).app A.obj ≫ diagShiftCounit f 1 A.obj ≫
          ((DbCoh _).ι.commShiftIso (1 : ℤ)).inv.app A := by
  rw [eq_diagDbIso_inv_comp_iff]
  exact forall_congr' fun A ↦ by rw [diagShiftDbIso_hom_app_hom_eq]

attribute [local instance] shiftFunctorSignedCommShift

/-- The adjunction defined by `ζ` commutes with the shifts if `ζ` does. -/
theorem commShift_diagSumAdjunction [NatTrans.CommShift ζ ℤ] :
    (diagSumAdjunction hf ζ).CommShift ℤ := by
  have h₁ : NatTrans.CommShift (diagSumBaseAdjunction hf).unit ℤ :=
    (commShift_diagSumBaseAdjunction hf).commShift_unit
  have h₂ : NatTrans.CommShift ((diagSumBaseAdjunction hf).unit ≫
      Functor.whiskerLeft _ (diagSumAut hf ζ).hom) ℤ := inferInstance
  rw [diagSumAdjunction_eq_twist]
  exact Adjunction.CommShift.mk' _ _ h₂

variable (ζ) in
/-- The unit of the adjunction defined by `ζ` is the unit of the direct sum of the adjunctions
`𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]`, twisted by the automorphism `diagSumAut`. -/
theorem diagSumAdjunction_unit_eq : (diagSumAdjunction hf ζ).unit =
    (diagSumBaseAdjunction hf).unit ≫
      Functor.whiskerLeft _ (diagSumAut hf ζ).hom := by
  rw [diagSumAdjunction_eq_twist, CategoricalPreliminaries.Adjunction.twist_unit]

variable (ζ) in
/-- The counit of the adjunction defined by `ζ` is the counit of the direct sum of the adjunctions
`𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]`, twisted by the inverse of the automorphism `diagSumAut`. -/
theorem diagSumAdjunction_counit_eq : (diagSumAdjunction hf ζ).counit =
    Functor.whiskerRight (diagSumAut hf ζ).inv _ ≫
      (diagSumBaseAdjunction hf).counit := by
  rw [diagSumAdjunction_eq_twist, CategoricalPreliminaries.Adjunction.twist_counit]

private theorem comp_hom_eq {N N' : D B S hS (Limits.pullback f f)}
    {hN : preservesDbCoh f f N} {hN' : preservesDbCoh f f N'} {w : N ⟶ N'}
    {A G : (DbCoh Y).FullSubcategory} {t : (transformDb hN').obj A ⟶ G}
    {r : (transformDb hN).obj A ⟶ G} (h : (transformDbMap hN hN' w).app A ≫ t = r) :
    (transformOverMap f f w).app A.obj ≫ t.hom = r.hom :=
  (congr_arg (· ≫ _) (transformDbMap_app_hom hN hN' w A)).symm.trans (congr_arg (·.hom) h)

variable (ζ) in
/-- The components of the counit of the adjunction defined by `ζ`, in `D(Y)`. -/
theorem diagSumAdjunction_counit_components_hom (A : (DbCoh Y).FullSubcategory) :
    letI ε := ((diagCompositeIso hf (-1) 1 (by simp)).hom.app A).hom ≫
      ((diagSumAdjunction hf ζ).counit.app A).hom
    (transformOverMap f f (biprod.inl ≫ biprod.inl)).app A.obj ≫ ε =
        diagCounit f A.obj ∧
      (transformOverMap f f (biprod.inr ≫ biprod.inl)).app A.obj ≫ ε =
        -(diagShiftCounit f (-1) A.obj ≫
          ((DbCoh _).ι.commShiftIso (-1 : ℤ)).inv.app A ≫ (ζ.app (A⟦(-1 : ℤ)⟧) ≫
            (shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by simp)).hom.app A).hom) ∧
      (transformOverMap f f (biprod.inl ≫ biprod.inr)).app A.obj ≫ ε = 0 ∧
      (transformOverMap f f (biprod.inr ≫ biprod.inr)).app A.obj ≫ ε =
        diagCounit f A.obj := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := diagCompositeIso_hom_comp_counit hf (ζ := ζ) A
  have h₂ := (diagShiftDbIso_hom_app_hom_eq hf (-1) A)
  refine ⟨(comp_hom_eq e₁).trans (diagDbIso_hom_app_hom_eq hf A),
    (comp_hom_eq e₂).trans ?_,
    comp_hom_eq e₃, (comp_hom_eq e₄).trans (diagDbIso_hom_app_hom_eq hf A)⟩
  exact congr_arg Neg.neg ((congr_arg (· ≫ _) h₂).trans (Category.assoc _ _ _))

variable [NatTrans.CommShift ζ ℤ] (h : ∀ w, ζ ≠ (diagDbIso hf).inv ≫
  transformDbMap (preservesDbCoh_diagKernel f hf) (preservesDbCoh_diagKernel_shift f hf 1) w ≫
    (diagShiftDbIso hf 1).hom)

include hf in
/-- The unit of the direct sum of the adjunctions `𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]` is induced by a morphism
of kernels, in `D(Y)`. -/
theorem exists_diagCounit_comp_diagSumBaseAdjunction_unit_eq :
    ∃ u : diagKernel f ⟶ diagCompositeKernel f 1 (-1),
      ∀ A, diagCounit f A.obj ≫ ((diagSumBaseAdjunction hf).unit.app A).hom =
        (transformOverMap f f u).app A.obj ≫
          ((diagCompositeIso hf 1 (-1) (by simp)).hom.app A).hom :=
  ⟨_, (eq_diagDbIso_inv_comp_iff hf _ _ _ _).1 (diagSumBaseAdjunction_unit hf)⟩

include h in
/-- If `ζ` is not induced by a morphism of kernels, neither is the automorphism `diagSumAut`, in
`D(Y)`. -/
theorem diagSumAut_hom_app_hom_ne (v : diagSumKernel f (-1) ⟶ diagSumKernel f (-1)) :
    ¬ ∀ A, ((diagSumAut hf ζ).hom.app A).hom =
      (transformOverMap f f v).app A.obj :=
  fun hv ↦ diagSumAut_hom_ne hf h v (natTrans_ext fun A ↦
    (hv A).trans (transformDbMap_app_hom _ _ v A).symm)

/-- For a smooth proper curve `X` over `k` there is a transformation `ζ : 𝟭 ⟶ [1]` of `D^b_coh(X)`
that commutes with the shifts and is not induced by a morphism of kernels. -/
theorem exists_natTrans_shift_one_ne_of_isCurve {k : Type u} [Field k]
    {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {X : BigFppfOver B S hS}
    (π : X ⟶ AlgebraicSpace.fieldObject hS hk σ)
    [IsProper (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [Smooth (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [IsCurve k (X := (BigFppfOver.toScheme B S hS).obj X) ((BigFppfOver.toScheme B S hS).map π)] :
    ∃ (hf : IsProperHom (schemeSpaceMap (hS := hS) π))
      (ζ : 𝟭 (DbCoh (schemeSpace (hS := hS) X)).FullSubcategory ⟶
        shiftFunctor (DbCoh (schemeSpace (hS := hS) X)).FullSubcategory (1 : ℤ)),
      NatTrans.CommShift ζ ℤ ∧
        ∀ w, ζ ≠ (diagDbIso hf).inv ≫ transformDbMap (preservesDbCoh_diagKernel _ hf)
          (preservesDbCoh_diagKernel_shift _ hf 1) w ≫ (diagShiftDbIso hf 1).hom := by
  let p : (BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.fieldObject hS hk σ) ⟶ Spec (.of k) :=
    𝟙 (Spec (.of k))
  have hp : (BigFppfOver.toScheme B S hS).map π ≫ p = (BigFppfOver.toScheme B S hS).map π :=
    Category.comp_id _
  have : IsIso p := inferInstanceAs (IsIso (𝟙 (Spec (.of k))))
  have : IsProper ((BigFppfOver.toScheme B S hS).map π ≫ p) := by rwa [hp]
  have : Smooth ((BigFppfOver.toScheme B S hS).map π ≫ p) := by rwa [hp]
  have : IsCurve k ((BigFppfOver.toScheme B S hS).map π ≫ p) := by rwa [hp]
  exact ⟨_, exists_natTrans_shift_one_ne p π⟩

end DCAG.IntegralTransform
