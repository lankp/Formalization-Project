/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced.Defs

/-!
# Characterizing lemmas for transformations induced by morphisms of kernels

Lemmas on the definitions of
`FourierMukaiTheory/IntegralTransform/Kernels/Induced/Defs.lean`: the
components and the functoriality of `Φ_w`, the condition that `Φ_K` preserves `D^b_coh`, and the
values of the maps for the kernels `RΔ_*𝒪` and `RΔ_*𝒪⟦n⟧`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

namespace DCAG

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace IntegralTransform

open DCAG.AlgebraicSpace

section Span

variable {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁) (q : W ⟶ Y₂)

/-- For a morphism of kernels `w : M ⟶ N` on a span `Y₁ ⟵ W ⟶ Y₂` with legs `p` and `q`, the
component of `Φ_w` at `A` is `Rq_*(Lp^*A ⊗ᴸ w)`. -/
theorem spanTransformMap_app {M N : D B S hS W} (w : M ⟶ N) (A : D B S hS Y₁) :
    (spanTransformMap p q w).app A = (push q).map (((tensor W).obj ((pull p).obj A)).map w) :=
  rfl

/-- The identity of a kernel on a span induces the identity of its transform. -/
@[simp]
theorem spanTransformMap_id (M : D B S hS W) : spanTransformMap p q (𝟙 M) = 𝟙 _ := by
  ext A
  simp [spanTransformMap_app]; rfl

/-- The transformation of span transforms induced by a morphism of kernels is compatible with
composition: `Φ_{w ≫ w'} = Φ_w ≫ Φ_{w'}`. -/
@[simp]
theorem spanTransformMap_comp {M N P : D B S hS W} (w : M ⟶ N) (w' : N ⟶ P) :
    spanTransformMap p q (w ≫ w') = spanTransformMap p q w ≫ spanTransformMap p q w' := by
  ext A
  simp [spanTransformMap_app]; rfl

/-- Isomorphic kernels on a span have isomorphic transforms. -/
@[simps]
def spanTransformMapIso {M N : D B S hS W} (e : M ≅ N) :
    spanTransform p q M ≅ spanTransform p q N where
  hom := spanTransformMap p q e.hom
  inv := spanTransformMap p q e.inv
  hom_inv_id := by rw [← spanTransformMap_comp, e.hom_inv_id, spanTransformMap_id]
  inv_hom_id := by rw [← spanTransformMap_comp, e.inv_hom_id, spanTransformMap_id]

end Span

section Over

variable {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z)

/-- `Φ_w` over `Z` is that of the span of the two projections of `Y₁ ×_Z Y₂`. -/
theorem transformOverMap_eq {M N : D B S hS (pullback g₁ g₂)} (w : M ⟶ N) :
    transformOverMap g₁ g₂ w = spanTransformMap (pullback.fst g₁ g₂) (pullback.snd g₁ g₂) w :=
  rfl

/-- For a morphism `w : M ⟶ N` of kernels on `Y₁ ×_Z Y₂` with projections `p₁`, `p₂`, the component
of `Φ_w` at `A` is `R(p₂)_*(L(p₁)^*A ⊗ᴸ w)`. -/
theorem transformOverMap_app {M N : D B S hS (pullback g₁ g₂)} (w : M ⟶ N) (A : D B S hS Y₁) :
    (transformOverMap g₁ g₂ w).app A =
      (push (pullback.snd g₁ g₂)).map
        (((tensor _).obj ((pull (pullback.fst g₁ g₂)).obj A)).map w) :=
  rfl

/-- The identity of a kernel on `Y₁ ×_Z Y₂` induces the identity of its transform. -/
@[simp]
theorem transformOverMap_id (M : D B S hS (pullback g₁ g₂)) :
    transformOverMap g₁ g₂ (𝟙 M) = 𝟙 _ :=
  (transformOverMap_eq g₁ g₂ _).trans (spanTransformMap_id _ _ M)

/-- The transformation induced by a morphism of kernels on `Y₁ ×_Z Y₂` is compatible with
composition: `Φ_{w ≫ w'} = Φ_w ≫ Φ_{w'}`. -/
@[simp]
theorem transformOverMap_comp {M N P : D B S hS (pullback g₁ g₂)} (w : M ⟶ N) (w' : N ⟶ P) :
    transformOverMap g₁ g₂ (w ≫ w') = transformOverMap g₁ g₂ w ≫ transformOverMap g₁ g₂ w' := by
  simp only [transformOverMap_eq, spanTransformMap_comp]

variable {g₁ g₂} in
/-- `Φ_K` maps `D^b_coh(Y₁)` to `D^b_coh(Y₂)` if and only if `Φ_K(A)` is in `D^b_coh(Y₂)` for every
`A` in `D^b_coh(Y₁)`. -/
theorem preservesDbCoh_iff {K : D B S hS (pullback g₁ g₂)} :
    preservesDbCoh g₁ g₂ K ↔ ∀ A, DbCoh Y₁ A → DbCoh Y₂ ((transformOver g₁ g₂ K).obj A) :=
  .rfl

end Over

section Diagonal

variable {S' Y : AlgebraicSpaces B S hS}

/-- `Lp^* ⋙ LΔ^* ≅ 𝟭` as a composite of isomorphisms of AxiomMath's canonical datum. -/
theorem pullCompPullIso_eq {W : AlgebraicSpaces B S hS} (Δ : Y ⟶ W) (p : W ⟶ Y)
    (h : Δ ≫ p = 𝟙 Y) :
    pullCompPullIso Δ p h = (DerivedPullbackComposition.canonical B S hS).iso Δ p (𝟙 Y) h ≪≫
      (DerivedPullbackComposition.canonical B S hS).idIso Y :=
  rfl

/-- The comparison for a common section `Δ` of `p` and `q` as the composite that defines it. -/
theorem sectionCounit_eq {W : AlgebraicSpaces B S hS} (Δ : Y ⟶ W) (p q : W ⟶ Y)
    (hp : Δ ≫ p = 𝟙 Y) (hq : Δ ≫ q = 𝟙 Y) (A : D B S hS Y) :
    sectionCounit Δ p q hp hq A =
      (pullCompPullIso Δ q hq).inv.app
          ((push q).obj (tensorObj ((pull p).obj A) ((push Δ).obj (structureObj Y)))) ≫
        (pull Δ).map ((pullPushAdj q).counit.app
            (tensorObj ((pull p).obj A) ((push Δ).obj (structureObj Y)))) ≫
          (smallEtaleDerivedPullbackTensorIso Δ).hom.app
              ((pull p).obj A, (push Δ).obj (structureObj Y)) ≫
            ((tensor Y).obj ((pull Δ).obj ((pull p).obj A))).map
                ((pullPushAdj Δ).counit.app (structureObj Y)) ≫
              (smallEtaleDerivedTensorProduct B S hS Y).unitNatIso.hom.app
                  ((pull Δ).obj ((pull p).obj A)) ≫
                (pullCompPullIso Δ p hp).hom.app A :=
  rfl

variable (f : Y ⟶ S')

/-- The comparison `Φ_{RΔ_*𝒪_Y}(A) ⟶ A` is that of the section `Δ` of the two projections of
`Y ×_{S'} Y`. -/
theorem diagCounit_eq (A : D B S hS Y) :
    diagCounit f A = sectionCounit (W := pullback f f) (pullback.diagonal f) (pullback.fst f f)
      (pullback.snd f f) (pullback.diagonal_fst f) (pullback.diagonal_snd f) A :=
  rfl

/-- The comparison for the kernel `RΔ_*𝒪_Y⟦n⟧` as the composite that defines it. -/
theorem diagShiftCounit_eq (n : ℤ) (A : D B S hS Y) :
    diagShiftCounit f n A =
      letI : ((tensor (pullback f f)).obj ((pull (pullback.fst f f)).obj A)).CommShift ℤ :=
        (smallEtaleDerivedTensorProduct B S hS (pullback f f)).commShift_right _
      (((tensor (pullback f f)).obj ((pull (pullback.fst f f)).obj A) ⋙
          push (pullback.snd f f)).commShiftIso n).hom.app (diagKernel f) ≫ (diagCounit f A)⟦n⟧' :=
  rfl

/-- An isomorphism `κ : Φ_N ≅ Φ_{K_m} Φ_{K_n}` is the identification of the composite if and only if
its four components are those of the projections of the kernels, for every object of `D^b_coh`. -/
theorem isDiagCompositeIso_iff {f : Y ⟶ S'} {n m : ℤ} (hnm : n + m = 0)
    {hN : preservesDbCoh f f (diagCompositeKernel f n m)}
    {hn : preservesDbCoh f f (diagSumKernel f n)} {hm : preservesDbCoh f f (diagSumKernel f m)}
    (κ : transformDb hN ≅ transformDb hn ⋙ transformDb hm) :
    IsDiagCompositeIso f hnm κ ↔
    ∀ A : (DbCoh Y).FullSubcategory,
      let C : D B S hS Y := (transformOver f f (diagSumKernel f n)).obj A.obj
      let k : (transformOver f f (diagCompositeKernel f n m)).obj A.obj ⟶
        (transformOver f f (diagSumKernel f m)).obj C := (κ.hom.app A).hom
      let a : C ⟶ A.obj := (transformOverMap f f biprod.fst).app A.obj ≫ diagCounit f A.obj
      let b : C ⟶ A.obj⟦n⟧ :=
        (transformOverMap f f biprod.snd).app A.obj ≫ diagShiftCounit f n A.obj
      k ≫ (transformOverMap f f biprod.fst).app C ≫ diagCounit f C ≫ a =
          (transformOverMap f f (biprod.fst ≫ biprod.fst)).app A.obj ≫ diagCounit f A.obj ∧
        k ≫ (transformOverMap f f biprod.fst).app C ≫ diagCounit f C ≫ b =
          (transformOverMap f f (biprod.fst ≫ biprod.snd)).app A.obj ≫ diagShiftCounit f n A.obj ∧
        k ≫ (transformOverMap f f biprod.snd).app C ≫ diagShiftCounit f m C ≫ a⟦m⟧' =
          (transformOverMap f f (biprod.snd ≫ biprod.fst)).app A.obj ≫ diagShiftCounit f m A.obj ∧
        k ≫ (transformOverMap f f biprod.snd).app C ≫ diagShiftCounit f m C ≫ b⟦m⟧' ≫
            (shiftFunctorCompIsoId (D B S hS Y) n m hnm).hom.app A.obj =
          (transformOverMap f f (biprod.snd ≫ biprod.snd)).app A.obj ≫ diagCounit f A.obj :=
  .rfl

end Diagonal

end IntegralTransform

end DCAG
