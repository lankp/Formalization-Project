/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.CategoryTheory.Shift.MapShiftInverse
import FourierMukai.IntegralTransform.Kernels.DiagonalSum

/-!
# The counit of the adjunction between sums of shifts of the diagonal kernel

Let `f : Y ⟶ S'` be a proper morphism of algebraic spaces with diagonal `Δ`, let `K = RΔ_*𝒪_Y ⊕
RΔ_*𝒪_Y⟦1⟧` and `Kʳ = RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦-1⟧`, and let `ζ : 𝟭 ⟶ [1]` be a transformation of
`D^b_coh(Y)` that commutes with the shifts and is not induced by a morphism of kernels. Then the
counit of the adjunction `Φ_K ⊣ Φ_{Kʳ}` defined by `ζ` is not induced by a morphism of kernels, and
neither is the automorphism of `Φ_{Kʳ}` with matrix `(1, ζ; 0, 1)`: either morphism of kernels
would induce the transformation `[-1] ⟶ 𝟭` given by `ζ`, and its shift would induce `ζ`.

## Main definitions

* `FourierMukai.IntegralTransform.shiftDiagHom`: the morphism `RΔ_*𝒪_Y ⟶ RΔ_*𝒪_Y⟦1⟧` given by the
  shift of a morphism `RΔ_*𝒪_Y⟦-1⟧ ⟶ RΔ_*𝒪_Y`.

## Main results

* `FourierMukai.IntegralTransform.transformDbMap_shiftDiagHom_app`: the transformation it induces.
* `FourierMukai.IntegralTransform.diagSumAdjunction_counit_components`: the components of the
  counit.
* `FourierMukai.IntegralTransform.diagSumAdjunction_counit_ne`,
  `FourierMukai.IntegralTransform.diagSumAut_hom_ne`: the two statements above.

## References

* [GL26] Remark C.5 (`cmp:rem:enhanced`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.IntegralTransform

open FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries.Adjunction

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
  {f : Y ⟶ S'} (hf : IsProperHom f)

/-! ### Morphisms of kernels `RΔ_*𝒪_Y⟦-1⟧ ⟶ RΔ_*𝒪_Y` -/

/-- The morphism `RΔ_*𝒪_Y ≅ RΔ_*𝒪_Y⟦-1⟧⟦1⟧ ⟶ RΔ_*𝒪_Y⟦1⟧` given by the shift of a morphism
`RΔ_*𝒪_Y⟦-1⟧ ⟶ RΔ_*𝒪_Y`. -/
def shiftDiagHom (w : (diagKernel f)⟦(-1 : ℤ)⟧ ⟶ diagKernel f) :
    diagKernel f ⟶ (diagKernel f)⟦(1 : ℤ)⟧ :=
  (shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by simp)).inv.app _ ≫ w⟦(1 : ℤ)⟧'

/-- If a morphism `w : RΔ_*𝒪_Y⟦-1⟧ ⟶ RΔ_*𝒪_Y` induces `φ : E⟦-1⟧ ⟶ E` at `E ∈ D(Y)`, the morphism
`RΔ_*𝒪_Y ⟶ RΔ_*𝒪_Y⟦1⟧` given by its shift induces `E ≅ E⟦-1⟧⟦1⟧ ⟶ E⟦1⟧`. -/
theorem transformOverMap_shiftDiagHom_app (w : (diagKernel f)⟦(-1 : ℤ)⟧ ⟶ diagKernel f)
    {E : D B S hS Y} (φ : E⟦(-1 : ℤ)⟧ ⟶ E)
    (h : (transformOverMap f f w).app E ≫ (diagTransLeft f).app E =
      (diagShiftTrans f (-1)).app E ≫ φ) :
    (transformOverMap f f (shiftDiagHom w)).app E ≫ (diagShiftTrans f 1).app E =
      (diagTransLeft f).app E ≫
        (shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by simp)).inv.app E ≫ φ⟦(1 : ℤ)⟧' := by
  let H := kernelFunctor (pullback.fst f f) (pullback.snd f f) E
  have h' (n : ℤ) : (diagShiftTrans f n).app E =
      (H.commShiftIso n).hom.app (diagKernel f) ≫ ((diagTransLeft f).app E)⟦n⟧' :=
    congr_arg (_ ≫ ·) (Category.comp_id _)
  have := H.map_shiftFunctorCompIsoId_inv_comp_shift ((diagTransLeft f).app E) w φ
    (h.trans ((congr_arg (· ≫ φ) (h' (-1))).trans (Category.assoc _ _ _)))
  exact (congr_arg (_ ≫ ·) (h' 1)).trans this

/-- The comparison `Φ_{RΔ_*𝒪_Y⟦n⟧} ≅ [n]` on `D^b_coh(Y)` is that on `D(Y)`. -/
theorem diagShiftDbIso_hom_app_hom (n : ℤ) (A : (DbCoh Y).FullSubcategory) :
    ((diagShiftDbIso hf n).hom.app A).hom =
      (diagShiftTrans f n).app A.obj ≫ ((DbCoh Y).ι.commShiftIso n).inv.app A :=
  ObjectProperty.homOfRestrict_app_hom _ _ _ A

/-- The comparison `Φ_{RΔ_*𝒪_Y} ≅ 𝟭` on `D^b_coh(Y)` is that on `D(Y)`. -/
theorem diagDbIso_hom_app_hom (A : (DbCoh Y).FullSubcategory) :
    ((diagDbIso hf).hom.app A).hom = (diagTransLeft f).app A.obj :=
  (ObjectProperty.homOfRestrict_app_hom _ _ _ A).trans
    ((congr_arg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _))

/-- If a morphism `w : RΔ_*𝒪_Y⟦-1⟧ ⟶ RΔ_*𝒪_Y` induces `ψ : [-1] ⟶ 𝟭` on `D^b_coh(Y)`, the morphism
`RΔ_*𝒪_Y ⟶ RΔ_*𝒪_Y⟦1⟧` given by its shift induces `𝟭 ≅ [1][-1] ⟶ [1]`. -/
theorem transformDbMap_shiftDiagHom_app (w : (diagKernel f)⟦(-1 : ℤ)⟧ ⟶ diagKernel f)
    (ψ : shiftFunctor (DbCoh Y).FullSubcategory (-1 : ℤ) ⟶ 𝟭 _)
    (h : transformDbMap (preservesDbCoh_diagKernel_shift f hf (-1)) (preservesDbCoh_diagKernel f hf)
      w ≫ (diagDbIso hf).hom = (diagShiftDbIso hf (-1)).hom ≫ ψ) (A : (DbCoh Y).FullSubcategory) :
    (transformDbMap (preservesDbCoh_diagKernel f hf) (preservesDbCoh_diagKernel_shift f hf 1)
        (shiftDiagHom w)).app A ≫ (diagShiftDbIso hf 1).hom.app A =
      (diagDbIso hf).hom.app A ≫
        (shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by simp)).inv.app A ≫ (ψ.app A)⟦(1 : ℤ)⟧' := by
  let ι := (DbCoh Y).ι
  let φ : A.obj⟦(-1 : ℤ)⟧ ⟶ A.obj := (ι.commShiftIso (-1 : ℤ)).inv.app A ≫ ι.map (ψ.app A)
  have h₁ : (transformOverMap f f w).app A.obj ≫ (diagTransLeft f).app A.obj =
      (diagShiftTrans f (-1)).app A.obj ≫ φ := by
    have h' := congr_arg (fun α ↦ ι.map (α.app A)) h
    exact ((congr_arg₂ (· ≫ ·) (transformDbMap_app_hom _ _ w A)
      (diagDbIso_hom_app_hom hf A)).symm.trans h').trans
        ((congr_arg (· ≫ _) (diagShiftDbIso_hom_app_hom hf (-1) A)).trans (Category.assoc _ _ _))
  have h₂ := transformOverMap_shiftDiagHom_app w φ h₁
  have h₃ := ι.map_shiftFunctorCompIsoId_inv_comp_shift' (ψ.app A)
  apply ι.map_injective
  rw [ι.map_comp, ι.map_comp, h₃]
  exact (congr_arg₂ (· ≫ ·) (transformDbMap_app_hom _ _ _ A)
    (diagShiftDbIso_hom_app_hom hf 1 A)).trans ((Category.assoc _ _ _).symm.trans
      ((congr_arg (· ≫ _) h₂).trans ((Category.assoc _ _ _).trans
        (congr_arg (· ≫ _) (diagDbIso_hom_app_hom hf A).symm))))

/-- The inclusion of `[n]` into the transform with kernel `RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧` is induced by the
inclusion of kernels. -/
theorem diagShiftDbIso_hom_comp_inr (n : ℤ) :
    (diagShiftDbIso hf n).hom ≫ (diagSumBicone hf n).inr =
      transformDbMap (preservesDbCoh_diagKernel_shift f hf n) (preservesDbCoh_diagSum hf n)
        biprod.inr :=
  Iso.hom_inv_id_assoc _ _

section Mate

variable {ζ : 𝟭 (DbCoh Y).FullSubcategory ⟶ shiftFunctor (DbCoh Y).FullSubcategory (1 : ℤ)}
  [NatTrans.CommShift ζ ℤ]
  (hζ : ∀ w : diagKernel f ⟶ (diagKernel f)⟦(1 : ℤ)⟧, ζ ≠ (diagDbIso hf).inv ≫
    transformDbMap (preservesDbCoh_diagKernel f hf) (preservesDbCoh_diagKernel_shift f hf 1) w ≫
      (diagShiftDbIso hf 1).hom)

include hζ in
/-- **If `ζ : 𝟭 ⟶ [1]` is not induced by a morphism of kernels, neither is the transformation
`[-1] ⟶ 𝟭` that it defines**: a morphism `RΔ_*𝒪_Y⟦-1⟧ ⟶ RΔ_*𝒪_Y` inducing the latter gives one
`RΔ_*𝒪_Y ⟶ RΔ_*𝒪_Y⟦1⟧` inducing `-ζ`. -/
theorem transformDbMap_comp_ne_shiftMate (w : (diagKernel f)⟦(-1 : ℤ)⟧ ⟶ diagKernel f) :
    transformDbMap (preservesDbCoh_diagKernel_shift f hf (-1)) (preservesDbCoh_diagKernel f hf)
      w ≫ (diagDbIso hf).hom ≠ (diagShiftDbIso hf (-1)).hom ≫ shiftMate ζ := by
  intro h
  have h₁ : transformDbMap (preservesDbCoh_diagKernel f hf)
      (preservesDbCoh_diagKernel_shift f hf 1) (shiftDiagHom w) ≫ (diagShiftDbIso hf 1).hom =
        -((diagDbIso hf).hom ≫ ζ) := by
    ext1
    ext1 A
    refine (transformDbMap_shiftDiagHom_app hf w (shiftMate ζ) h A).trans ?_
    rw [shiftMate_app, shiftFunctorCompIsoId_inv_app_comp_shift ζ A]
    exact Preadditive.comp_neg _ _
  refine hζ (-shiftDiagHom w) ?_
  rw [transformDbMap_neg, Preadditive.neg_comp, h₁, neg_neg, Iso.inv_hom_id_assoc]

include hζ in
/-- **If `ζ` is not induced by a morphism of kernels, neither is the automorphism `τ`** of `Φ_{Kʳ}`
with matrix `(1, ζ; 0, 1)`, as `ζ` gives one of its entries. -/
theorem diagSumAut_hom_ne
    (v : diagKernel f ⊞ (diagKernel f)⟦(-1 : ℤ)⟧ ⟶ diagKernel f ⊞ (diagKernel f)⟦(-1 : ℤ)⟧) :
    (diagSumAut hf ζ).hom ≠
      transformDbMap (preservesDbCoh_diagSum hf (-1)) (preservesDbCoh_diagSum hf (-1)) v := by
  intro h
  refine transformDbMap_comp_ne_shiftMate hf hζ (biprod.inr ≫ v ≫ biprod.fst) ?_
  have h₁ : (diagSumBicone hf (-1)).inr ≫ transformDbMap (preservesDbCoh_diagSum hf (-1))
      (preservesDbCoh_diagSum hf (-1)) v ≫ (diagSumBicone hf (-1)).fst = shiftMate ζ :=
    (congr_arg (fun α ↦ (diagSumBicone hf (-1)).inr ≫ α ≫ (diagSumBicone hf (-1)).fst) h).symm.trans
      (inr_comp_unipotent_hom_comp_fst (shiftMate ζ))
  rw [← h₁, ← transformDbMap_comp (hL := preservesDbCoh_diagSum hf (-1)),
    ← transformDbMap_comp (hL := preservesDbCoh_diagSum hf (-1))]
  exact ((Category.assoc _ _ _).trans (congr_arg (_ ≫ ·) (Category.assoc _ _ _))).trans
    ((congr_arg (· ≫ _) (diagShiftDbIso_hom_comp_inr hf (-1)).symm).trans (Category.assoc _ _ _))

end Mate

/-! ### The counit -/

variable (ζ : 𝟭 (DbCoh Y).FullSubcategory ⟶ shiftFunctor (DbCoh Y).FullSubcategory (1 : ℤ))

/-- **The components of the counit of the adjunction defined by `ζ`** at `A ∈ D^b_coh(Y)`: under
`Φ_K Φ_{Kʳ} ≅ 𝟭 ⊕ [-1] ⊕ [1] ⊕ 𝟭` they are `(1, -ζ, 0, 1)`. The last component is the canonical
isomorphism `A⟦-1⟧⟦1⟧ ≅ A`, and `-ζ` stands for `A⟦-1⟧ ⟶ A⟦-1⟧⟦1⟧ ≅ A`. -/
theorem diagSumAdjunction_counit_components (A : (DbCoh Y).FullSubcategory) :
    letI bF := diagSumBicone hf 1
    letI bG := diagSumBicone hf (-1)
    letI ε := (diagSumAdjunction hf ζ).counit
    letI e := shiftFunctorCompIsoId (DbCoh Y).FullSubcategory (-1 : ℤ) 1 (by simp)
    bG.inl.app A ≫ bF.inl.app (bG.pt.obj A) ≫ ε.app A = 𝟙 A ∧
      bG.inr.app A ≫ bF.inl.app (bG.pt.obj A) ≫ ε.app A =
        -(ζ.app (A⟦(-1 : ℤ)⟧) ≫ e.hom.app A) ∧
      (bG.inl.app A)⟦(1 : ℤ)⟧' ≫ bF.inr.app (bG.pt.obj A) ≫ ε.app A = 0 ∧
      (bG.inr.app A)⟦(1 : ℤ)⟧' ≫ bF.inr.app (bG.pt.obj A) ≫ ε.app A = e.hom.app A :=
  twistedShiftSum_counit_components (isBilimitDiagSumBicone hf 1)
    (isBilimitDiagSumBicone hf (-1)) ζ A

variable {ζ} [NatTrans.CommShift ζ ℤ]

/-- **If `ζ` is not induced by a morphism of kernels, neither is the counit of the adjunction
defined by `ζ`.** -/
theorem diagSumAdjunction_counit_ne
    (hζ : ∀ w : diagKernel f ⟶ (diagKernel f)⟦(1 : ℤ)⟧, ζ ≠ (diagDbIso hf).inv ≫
      transformDbMap (preservesDbCoh_diagKernel f hf) (preservesDbCoh_diagKernel_shift f hf 1) w ≫
        (diagShiftDbIso hf 1).hom)
    (v : diagCompositeKernel f (-1) 1 ⟶ diagKernel f) :
    (diagSumAdjunction hf ζ).counit ≠ (diagCompositeIso hf (-1) 1 (by simp)).inv ≫
      transformDbMap (preservesDbCoh_diagCompositeKernel hf (-1) 1) (preservesDbCoh_diagKernel f hf)
        v ≫ (diagDbIso hf).hom := by
  intro h
  have h₀ : (diagCompositeIso hf (-1) 1 (by simp)).hom ≫ (diagSumAdjunction hf ζ).counit =
      transformDbMap (preservesDbCoh_diagCompositeKernel hf (-1) 1) (preservesDbCoh_diagKernel f hf)
        v ≫ (diagDbIso hf).hom := (Iso.eq_inv_comp _).1 h
  have h₁ := transformDbMap_inl_comp_diagCompositeIso_hom hf (-1) 1 (by simp)
  have h₂ := inr_comp_twistedShiftSum_counit (isBilimitDiagSumBicone hf 1)
    (isBilimitDiagSumBicone hf (-1)) ζ
  refine transformDbMap_comp_ne_shiftMate hf hζ (-(biprod.inr ≫ biprod.inl ≫ v)) ?_
  rw [transformDbMap_neg, Preadditive.neg_comp, neg_eq_iff_eq_neg, ← Preadditive.comp_neg, ← h₂,
    ← transformDbMap_comp (hL := preservesDbCoh_diagSum hf (-1)),
    ← transformDbMap_comp (hL := preservesDbCoh_diagCompositeKernel hf (-1) 1), Category.assoc,
    Category.assoc, ← h₀, ← diagShiftDbIso_hom_comp_inr hf]
  refine (Category.assoc _ _ _).trans ?_
  exact congr_arg (fun α ↦ (diagShiftDbIso hf (-1)).hom ≫ (diagSumBicone hf (-1)).inr ≫ α)
    ((Category.assoc _ _ _).symm.trans ((congr_arg (· ≫ (diagSumAdjunction hf ζ).counit) h₁).trans
      (Category.assoc _ _ _)))

end FourierMukai.IntegralTransform
