/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CategoricalPreliminaries.Mates.TwistedSum
public import FourierMukai.ForMathlib.CategoryTheory.Preadditive.BinaryBicone
public import FourierMukai.IntegralTransform.Kernels.BoundedCoherentTransform

/-!
# The kernels `RΔ_*𝒪 ⊕ RΔ_*𝒪[1]` and `RΔ_*𝒪 ⊕ RΔ_*𝒪[-1]`

Let `f : Y ⟶ S'` be a proper morphism of algebraic spaces with diagonal `Δ`. On `D^b_coh(Y)` the
transforms with the kernels `K = RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦1⟧` and `Kʳ = RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦-1⟧` are the
functors `𝟭 ⊕ [1]` and `𝟭 ⊕ [-1]`. For every transformation `ζ : 𝟭 ⟶ [1]` that commutes with the
shifts, there is an adjunction `Φ_K ⊣ Φ_{Kʳ}` that commutes with the shifts and whose unit has the
component `ζ`. If `ζ` is not induced by a morphism of kernels `RΔ_*𝒪_Y ⟶ RΔ_*𝒪_Y⟦1⟧`, the unit is
not induced by a morphism of kernels. This is the last part of the proof of [GL26, Example-Claim
C.4].

## Main definitions

* `FourierMukai.IntegralTransform.diagDbIso`: `Φ_{RΔ_*𝒪_Y} ≅ 𝟭` on `D^b_coh(Y)`.
* `FourierMukai.IntegralTransform.diagShiftDbIso`: `Φ_{RΔ_*𝒪_Y⟦n⟧} ≅ shiftFunctor n` on
  `D^b_coh(Y)`.
* `FourierMukai.IntegralTransform.diagSumBicone`: the transform with kernel `RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧`
  is `𝟭 ⊕ [n]` on `D^b_coh(Y)`.
* `FourierMukai.IntegralTransform.isBilimitDiagSumBicone`:
  `FourierMukai.IntegralTransform.diagSumBicone` is a direct sum.
* `FourierMukai.IntegralTransform.diagSumBaseAdjunction`: the adjunction `Φ_K ⊣ Φ_{Kʳ}`, for `K =
  RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦1⟧` and `Kʳ = RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦-1⟧`, that is the direct sum of the
  adjunctions `𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]`.
* `FourierMukai.IntegralTransform.diagSumAut`: the automorphism `τ` of `Φ_{Kʳ} ≅ 𝟭 ⊕ [-1]` with
  matrix `(1, ζ; 0, 1)`.
* `FourierMukai.IntegralTransform.diagSumAdjunction`: the adjunction `Φ_K ⊣ Φ_{Kʳ}` defined by `ζ
  : 𝟭 ⟶ [1]`, for `K = RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦1⟧` and `Kʳ = RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦-1⟧`: the direct sum of
  the adjunctions `𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]`, twisted by the automorphism `(1, ζ; 0, 1)` of `𝟭 ⊕
  [-1]`.

## Main results

* `FourierMukai.IntegralTransform.preservesDbCoh_diagSum`: the transform with kernel `RΔ_*𝒪_Y ⊕
  RΔ_*𝒪_Y⟦n⟧` maps `D^b_coh(Y)` to itself.
* `FourierMukai.IntegralTransform.preservesDbCoh_diagCompositeKernel`: the transform with kernel
  `FourierMukai.IntegralTransform.diagCompositeKernel` maps `D^b_coh(Y)` to itself.

## References

* [GL26] Lemma C.1 (`cmp:lem:units`), Definition C.3 (`cmp:def:induced`), Example-Claim C.4
  (`cmp:ex:unit`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.IntegralTransform

open FourierMukai.CategoricalPreliminaries

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
-- The zero morphisms of `D^b_coh` are those of its preadditive structure, as in the lemmas on
-- additive functors.
attribute [-instance] ObjectProperty.instHasZeroMorphismsFullSubcategory
attribute [local instance] shiftFunctorSignedCommShift

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y : AlgebraicSpaces B S hS} {f : Y ⟶ S'} (hf : IsProperHom f)

/-- `Φ_{RΔ_*𝒪_Y} ≅ 𝟭` on `D^b_coh(Y)`. -/
def diagDbIso : transformDb (preservesDbCoh_diagKernel f hf) ≅ 𝟭 (DbCoh Y).FullSubcategory :=
  have := isIso_diagDbTrans f hf (preservesDbCoh_diagKernel f hf)
  asIso (diagDbTrans f (preservesDbCoh_diagKernel f hf))

/-- `diagDbIso` is the comparison `diagDbTrans`. -/
theorem diagDbIso_hom : (diagDbIso hf).hom = diagDbTrans f (preservesDbCoh_diagKernel f hf) :=
  rfl

/-- The comparison `Φ_{RΔ_*𝒪_Y} ≅ 𝟭` on `D^b_coh(Y)` is that on `D(Y)`. -/
theorem diagDbIso_hom_app_hom (A : (DbCoh Y).FullSubcategory) :
    ((diagDbIso hf).hom.app A).hom = (diagTransLeft f).app A.obj :=
  diagDbTrans_app_hom f _ A

/-- `Φ_{RΔ_*𝒪_Y⟦n⟧} ≅ shiftFunctor n` on `D^b_coh(Y)`. -/
def diagShiftDbIso (n : ℤ) : transformDb (preservesDbCoh_diagKernel_shift f hf n) ≅
    shiftFunctor (DbCoh Y).FullSubcategory n :=
  have := isIso_diagShiftDbTrans f hf n (preservesDbCoh_diagKernel_shift f hf n)
  asIso (diagShiftDbTrans f n (preservesDbCoh_diagKernel_shift f hf n))

/-- `diagShiftDbIso` is the comparison `diagShiftDbTrans`. -/
theorem diagShiftDbIso_hom (n : ℤ) :
    (diagShiftDbIso hf n).hom = diagShiftDbTrans f n (preservesDbCoh_diagKernel_shift f hf n) :=
  rfl

/-- The comparison `Φ_{RΔ_*𝒪_Y⟦n⟧} ≅ [n]` on `D^b_coh(Y)` is that on `D(Y)`. -/
theorem diagShiftDbIso_hom_app_hom (n : ℤ) (A : (DbCoh Y).FullSubcategory) :
    ((diagShiftDbIso hf n).hom.app A).hom =
      (diagShiftTrans f n).app A.obj ≫ ((DbCoh Y).ι.commShiftIso n).inv.app A :=
  diagShiftDbTrans_app_hom f n _ A

instance commShift_diagDbIso_hom : NatTrans.CommShift (diagDbIso hf).hom ℤ :=
  commShift_diagDbTrans f _

instance commShift_diagShiftDbIso_hom (n : ℤ) :
    NatTrans.CommShift (diagShiftDbIso hf n).hom ℤ :=
  commShift_diagShiftDbTrans f n _

/-- **The transform with kernel `RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧` is `𝟭 ⊕ [n]`** on `D^b_coh(Y)`. -/
abbrev diagSumBicone (n : ℤ) : BinaryBicone (𝟭 (DbCoh Y).FullSubcategory)
    (shiftFunctor (DbCoh Y).FullSubcategory n) :=
  (transformDbBicone (preservesDbCoh_diagKernel f hf)
    (preservesDbCoh_diagKernel_shift f hf n)).ofIso (diagDbIso hf) (diagShiftDbIso hf n)

/-- `FourierMukai.IntegralTransform.diagSumBicone` is a direct sum. -/
def isBilimitDiagSumBicone (n : ℤ) : (diagSumBicone hf n).IsBilimit :=
  BinaryBicone.IsBilimit.ofIso (isBilimitTransformDbBicone _ _) _ _

/-- The adjunction `Φ_K ⊣ Φ_{Kʳ}`, for `K = RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦1⟧` and
`Kʳ = RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦-1⟧`, that is the direct sum of the adjunctions `𝟭 ⊣ 𝟭` and
`[1] ⊣ [-1]`. -/
def diagSumBaseAdjunction : (diagSumBicone hf 1).pt ⊣ (diagSumBicone hf (-1)).pt :=
  Adjunction.biprod CategoryTheory.Adjunction.id
    (shiftAdjunction (DbCoh Y).FullSubcategory 1 (-1) (by simp))
    (isBilimitDiagSumBicone hf 1) (isBilimitDiagSumBicone hf (-1))

/-- `diagSumBaseAdjunction` is the direct sum of the adjunctions `𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]`. -/
theorem diagSumBaseAdjunction_eq :
    diagSumBaseAdjunction hf = Adjunction.biprod CategoryTheory.Adjunction.id
      (shiftAdjunction (DbCoh Y).FullSubcategory 1 (-1) (by simp))
      (isBilimitDiagSumBicone hf 1) (isBilimitDiagSumBicone hf (-1)) :=
  rfl

instance commShift_diagSumBaseAdjunction : (diagSumBaseAdjunction hf).CommShift ℤ :=
  Adjunction.commShift_biprod _ _ _ _

/-- The automorphism `τ` of `Φ_{Kʳ} ≅ 𝟭 ⊕ [-1]` with matrix `(1, ζ; 0, 1)`. -/
def diagSumAut (ζ : 𝟭 (DbCoh Y).FullSubcategory ⟶
    shiftFunctor (DbCoh Y).FullSubcategory (1 : ℤ)) :
    (diagSumBicone hf (-1)).pt ≅ (diagSumBicone hf (-1)).pt :=
  Adjunction.unipotent (diagSumBicone hf (-1)) (Adjunction.shiftMate ζ)

/-- `diagSumAut hf ζ` is the automorphism `(1, ν; 0, 1)` for the mate `ν` of `ζ`. -/
theorem diagSumAut_eq (ζ : 𝟭 (DbCoh Y).FullSubcategory ⟶
    shiftFunctor (DbCoh Y).FullSubcategory (1 : ℤ)) :
    diagSumAut hf ζ = Adjunction.unipotent (diagSumBicone hf (-1)) (Adjunction.shiftMate ζ) :=
  rfl

/-- **The adjunction `Φ_K ⊣ Φ_{Kʳ}` defined by `ζ : 𝟭 ⟶ [1]`**, for `K = RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦1⟧` and
`Kʳ = RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦-1⟧`: the direct sum of the adjunctions `𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]`, twisted by
the automorphism `(1, ζ; 0, 1)` of `𝟭 ⊕ [-1]`. -/
def diagSumAdjunction (ζ : 𝟭 (DbCoh Y).FullSubcategory ⟶
    shiftFunctor (DbCoh Y).FullSubcategory (1 : ℤ)) :
    (diagSumBicone hf 1).pt ⊣ (diagSumBicone hf (-1)).pt :=
  Adjunction.twistedShiftSum (isBilimitDiagSumBicone hf 1) (isBilimitDiagSumBicone hf (-1)) ζ

/-- `diagSumAdjunction hf ζ` is the twisted sum of `𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]` for `ζ`. -/
theorem diagSumAdjunction_eq (ζ : 𝟭 (DbCoh Y).FullSubcategory ⟶
    shiftFunctor (DbCoh Y).FullSubcategory (1 : ℤ)) :
    diagSumAdjunction hf ζ = Adjunction.twistedShiftSum (isBilimitDiagSumBicone hf 1)
      (isBilimitDiagSumBicone hf (-1)) ζ :=
  rfl

/-- The adjunction with component `ζ` is the direct sum of the adjunctions `𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]`,
twisted by the automorphism of the right adjoint defined by `ζ`. -/
theorem diagSumAdjunction_eq_twist (ζ : 𝟭 (DbCoh Y).FullSubcategory ⟶
    shiftFunctor (DbCoh Y).FullSubcategory (1 : ℤ)) :
    diagSumAdjunction hf ζ = Adjunction.twist (diagSumBaseAdjunction hf) (diagSumAut hf ζ) :=
  rfl

variable (ζ : 𝟭 (DbCoh Y).FullSubcategory ⟶ shiftFunctor (DbCoh Y).FullSubcategory (1 : ℤ))

/-- **The automorphism `τ` commutes with the shifts** if `ζ` does. -/
instance commShift_diagSumAut_hom [NatTrans.CommShift ζ ℤ] :
    NatTrans.CommShift (diagSumAut hf ζ).hom ℤ :=
  Adjunction.commShift_unipotent_hom (isBilimitDiagSumBicone hf (-1)) _ _

/-- **A component of the unit of the adjunction defined by `ζ` is `ζ`.** -/
theorem diagSumAdjunction_unit_comp :
    (diagSumAdjunction hf ζ).unit ≫
      Functor.whiskerRight (diagSumBicone hf 1).snd (diagSumBicone hf (-1)).pt ≫
        Functor.whiskerLeft _ (diagSumBicone hf (-1)).fst = ζ ≫ (Functor.rightUnitor _).inv :=
  Adjunction.twistedSum_unit_comp _ _ _ _ _

/-! ### The composites of the transforms -/

include hf in
/-- The transform with kernel `RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧` maps `D^b_coh(Y)` to itself. -/
theorem preservesDbCoh_diagSum (n : ℤ) :
    preservesDbCoh f f (diagKernel f ⊞ (diagKernel f)⟦n⟧) :=
  preservesDbCoh_biprod (preservesDbCoh_diagKernel f hf) (preservesDbCoh_diagKernel_shift f hf n)

include hf in
/-- For a proper morphism `f : Y ⟶ S'` with diagonal `Δ` and every integer `m`, the transform with
kernel `RΔ_*𝒪_Y⟦m⟧ ⊕ RΔ_*𝒪_Y` maps `D^b_coh(Y)` to itself. -/
theorem preservesDbCoh_shift_biprod_diagKernel (m : ℤ) :
    preservesDbCoh f f ((diagKernel f)⟦m⟧ ⊞ diagKernel f) :=
  preservesDbCoh_biprod (preservesDbCoh_diagKernel_shift f hf m) (preservesDbCoh_diagKernel f hf)

include hf in
/-- The transform with kernel `FourierMukai.IntegralTransform.diagCompositeKernel` maps `D^b_coh(Y)`
to itself. -/
theorem preservesDbCoh_diagCompositeKernel (n m : ℤ) :
    preservesDbCoh f f (diagCompositeKernel f n m) :=
  preservesDbCoh_biprod (preservesDbCoh_diagSum hf n) (preservesDbCoh_shift_biprod_diagKernel hf m)

section Composite

variable (n m : ℤ) (hnm : n + m = 0)

/-- For `n + m = 0` the transform with kernel `RΔ_*𝒪_Y⟦m⟧ ⊕ RΔ_*𝒪_Y` is `[m] ⊕ [n][m]`, hence the
composite of the transform with kernel `RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧` and `[m]`. -/
def diagSumShiftIso : transformDb (preservesDbCoh_shift_biprod_diagKernel hf m) ≅
    transformDb (preservesDbCoh_diagSum hf n) ⋙ shiftFunctor (DbCoh Y).FullSubcategory m :=
  BinaryBicone.isoOfIsBilimit
    (BinaryBicone.IsBilimit.ofIso (isBilimitTransformDbBicone
      (preservesDbCoh_diagKernel_shift f hf m) (preservesDbCoh_diagKernel f hf))
      (diagShiftDbIso hf m ≪≫ (Functor.leftUnitor _).symm)
      (diagDbIso hf ≪≫ asIso (shiftAdjunction (DbCoh Y).FullSubcategory n m hnm).unit))
    (BinaryBicone.isBilimitWhiskerRight (isBilimitDiagSumBicone hf n)
      (shiftFunctor (DbCoh Y).FullSubcategory m))

/-- **The composite of the transforms with kernels `RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧` and
`RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦m⟧`, for `n + m = 0`, is the transform with kernel
`RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧ ⊕ RΔ_*𝒪_Y⟦m⟧ ⊕ RΔ_*𝒪_Y`** on `D^b_coh(Y)`, as both are
`𝟭 ⊕ [n] ⊕ [m] ⊕ 𝟭` ([GL26, (`cmp:eq:composite`)]). -/
def diagCompositeIso : transformDb (preservesDbCoh_diagCompositeKernel hf n m) ≅
    transformDb (preservesDbCoh_diagSum hf n) ⋙ transformDb (preservesDbCoh_diagSum hf m) :=
  BinaryBicone.isoOfIsBilimit
    (BinaryBicone.IsBilimit.ofIso (isBilimitTransformDbBicone (preservesDbCoh_diagSum hf n)
      (preservesDbCoh_shift_biprod_diagKernel hf m)) (Functor.rightUnitor _).symm
        (diagSumShiftIso hf n m hnm))
    (BinaryBicone.isBilimitWhiskerLeft (transformDb (preservesDbCoh_diagSum hf n))
      (isBilimitDiagSumBicone hf m))

variable {n m} in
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

variable {n m} in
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

variable {n m} in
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

variable {n m} in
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

/-- The isomorphism `FourierMukai.IntegralTransform.diagSumShiftIso` commutes with the shifts. -/
instance commShift_diagSumShiftIso_hom : NatTrans.CommShift (diagSumShiftIso hf n m hnm).hom ℤ :=
  have : NatTrans.CommShift (diagShiftDbIso hf m ≪≫ (Functor.leftUnitor _).symm).hom ℤ :=
    inferInstanceAs (NatTrans.CommShift
      ((diagShiftDbIso hf m).hom ≫ (Functor.leftUnitor _).inv) ℤ)
  have : NatTrans.CommShift (diagDbIso hf ≪≫ asIso
      (shiftAdjunction (DbCoh Y).FullSubcategory n m hnm).unit).hom ℤ :=
    inferInstanceAs (NatTrans.CommShift ((diagDbIso hf).hom ≫
      (shiftAdjunction (DbCoh Y).FullSubcategory n m hnm).unit) ℤ)
  (BinaryBicone.commShift_isoOfIsBilimit_hom (A := ℤ)
    (BinaryBicone.IsBilimit.ofIso (isBilimitTransformDbBicone
      (preservesDbCoh_diagKernel_shift f hf m) (preservesDbCoh_diagKernel f hf))
      (diagShiftDbIso hf m ≪≫ (Functor.leftUnitor _).symm)
      (diagDbIso hf ≪≫ asIso (shiftAdjunction (DbCoh Y).FullSubcategory n m hnm).unit))
    (BinaryBicone.isBilimitWhiskerRight (isBilimitDiagSumBicone hf n)
      (shiftFunctor (DbCoh Y).FullSubcategory m)) :)

/-- **The isomorphism `FourierMukai.IntegralTransform.diagCompositeIso` commutes with the shifts.**
-/
instance commShift_diagCompositeIso_hom :
    NatTrans.CommShift (diagCompositeIso hf n m hnm).hom ℤ :=
  have : NatTrans.CommShift
      (Functor.rightUnitor (transformDb (preservesDbCoh_diagSum hf n))).symm.hom ℤ :=
    inferInstanceAs (NatTrans.CommShift (Functor.rightUnitor _).inv ℤ)
  (BinaryBicone.commShift_isoOfIsBilimit_hom (A := ℤ)
    (BinaryBicone.IsBilimit.ofIso (isBilimitTransformDbBicone (preservesDbCoh_diagSum hf n)
      (preservesDbCoh_shift_biprod_diagKernel hf m)) (Functor.rightUnitor _).symm
        (diagSumShiftIso hf n m hnm))
    (BinaryBicone.isBilimitWhiskerLeft (transformDb (preservesDbCoh_diagSum hf n))
      (isBilimitDiagSumBicone hf m)) :)

/-- The isomorphism `FourierMukai.IntegralTransform.diagCompositeIso` on the first summand. -/
theorem transformDbMap_inl_comp_diagCompositeIso_hom :
    transformDbMap (preservesDbCoh_diagSum hf n) (preservesDbCoh_diagCompositeKernel hf n m)
        biprod.inl ≫ (diagCompositeIso hf n m hnm).hom =
      (Functor.rightUnitor _).inv ≫ Functor.whiskerLeft _ (diagSumBicone hf m).inl :=
  (Iso.eq_inv_comp (Functor.rightUnitor _)).2 ((Category.assoc _ _ _).symm.trans
    (BinaryBicone.inl_isoOfIsBilimit_hom
      (BinaryBicone.IsBilimit.ofIso (isBilimitTransformDbBicone (preservesDbCoh_diagSum hf n)
        (preservesDbCoh_shift_biprod_diagKernel hf m)) (Functor.rightUnitor _).symm
          (diagSumShiftIso hf n m hnm))
      (BinaryBicone.isBilimitWhiskerLeft (transformDb (preservesDbCoh_diagSum hf n))
        (isBilimitDiagSumBicone hf m))))

/-- The isomorphism `FourierMukai.IntegralTransform.diagCompositeIso` on the second summand. -/
theorem transformDbMap_inr_comp_diagCompositeIso_hom :
    transformDbMap (preservesDbCoh_shift_biprod_diagKernel hf m)
      (preservesDbCoh_diagCompositeKernel hf n m)
        biprod.inr ≫ (diagCompositeIso hf n m hnm).hom =
      (diagSumShiftIso hf n m hnm).hom ≫ Functor.whiskerLeft _ (diagSumBicone hf m).inr :=
  (Iso.inv_comp_eq (diagSumShiftIso hf n m hnm)).1 ((Category.assoc _ _ _).symm.trans
    (BinaryBicone.inr_isoOfIsBilimit_hom
      (BinaryBicone.IsBilimit.ofIso (isBilimitTransformDbBicone (preservesDbCoh_diagSum hf n)
        (preservesDbCoh_shift_biprod_diagKernel hf m)) (Functor.rightUnitor _).symm
          (diagSumShiftIso hf n m hnm))
      (BinaryBicone.isBilimitWhiskerLeft (transformDb (preservesDbCoh_diagSum hf n))
        (isBilimitDiagSumBicone hf m))))

/-- The isomorphism `FourierMukai.IntegralTransform.diagSumShiftIso` on the summand with kernel
`RΔ_*𝒪_Y`. -/
theorem transformDbMap_inr_comp_diagSumShiftIso_hom :
    transformDbMap (preservesDbCoh_diagKernel f hf) (preservesDbCoh_shift_biprod_diagKernel hf m)
      biprod.inr ≫
        (diagSumShiftIso hf n m hnm).hom =
      ((diagDbIso hf).hom ≫ (shiftAdjunction (DbCoh Y).FullSubcategory n m hnm).unit) ≫
        Functor.whiskerRight (diagSumBicone hf n).inr (shiftFunctor (DbCoh Y).FullSubcategory m) :=
  (Iso.inv_comp_eq (diagDbIso hf ≪≫
      asIso (shiftAdjunction (DbCoh Y).FullSubcategory n m hnm).unit)).1
    ((Category.assoc _ _ _).symm.trans (BinaryBicone.inr_isoOfIsBilimit_hom
      (BinaryBicone.IsBilimit.ofIso (isBilimitTransformDbBicone
        (preservesDbCoh_diagKernel_shift f hf m) (preservesDbCoh_diagKernel f hf))
        (diagShiftDbIso hf m ≪≫ (Functor.leftUnitor _).symm)
        (diagDbIso hf ≪≫ asIso (shiftAdjunction (DbCoh Y).FullSubcategory n m hnm).unit))
      (BinaryBicone.isBilimitWhiskerRight (isBilimitDiagSumBicone hf n)
        (shiftFunctor (DbCoh Y).FullSubcategory m))))

end Composite

private theorem inv_comp_hom_comp_assoc {C : Type*} [Category* C] {X Y Z W V : C} (e : X ≅ Y)
    (a : Y ⟶ Z) (b : Z ⟶ W) (c : W ⟶ V) : e.inv ≫ ((e.hom ≫ a) ≫ b) ≫ c = a ≫ b ≫ c := by
  simp

/-- The summand `𝟭 ⟶ 𝟭 ⋙ 𝟭` of the unit in terms of kernels. -/
private lemma inv_comp_transformDbMap_inl_inl_comp_diagCompositeIso_hom :
    (diagDbIso hf).inv ≫ transformDbMap (preservesDbCoh_diagKernel f hf)
      (preservesDbCoh_diagCompositeKernel hf 1 (-1)) (biprod.inl ≫ biprod.inl) ≫
        (diagCompositeIso hf 1 (-1) (by simp)).hom = (diagSumBicone hf 1).inl ≫
          (Functor.rightUnitor _).inv ≫ Functor.whiskerLeft _ (diagSumBicone hf (-1)).inl := by
  rw [← transformDbMap_comp (hL := preservesDbCoh_diagSum hf 1), Category.assoc,
    transformDbMap_inl_comp_diagCompositeIso_hom]
  exact (Category.assoc _ _ _).symm

/-- The summand `𝟭 ⟶ [1] ⋙ [-1]` of the unit in terms of kernels. -/
private lemma inv_comp_transformDbMap_inr_inr_comp_diagCompositeIso_hom :
    (diagDbIso hf).inv ≫ transformDbMap (preservesDbCoh_diagKernel f hf)
      (preservesDbCoh_diagCompositeKernel hf 1 (-1)) (biprod.inr ≫ biprod.inr) ≫
        (diagCompositeIso hf 1 (-1) (by simp)).hom =
      (shiftAdjunction (DbCoh Y).FullSubcategory 1 (-1) (by simp)).unit ≫
        Functor.whiskerRight (diagSumBicone hf 1).inr (shiftFunctor _ (-1 : ℤ)) ≫
          Functor.whiskerLeft _ (diagSumBicone hf (-1)).inr := by
  rw [← transformDbMap_comp (hL := preservesDbCoh_shift_biprod_diagKernel hf (-1)),
    Category.assoc,
    transformDbMap_inr_comp_diagCompositeIso_hom]
  exact (congr_arg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((congr_arg (fun α ↦
    (diagDbIso hf).inv ≫ α ≫ Functor.whiskerLeft _ (diagSumBicone hf (-1)).inr)
      (transformDbMap_inr_comp_diagSumShiftIso_hom hf 1 (-1) (by simp))).trans
        (inv_comp_hom_comp_assoc _ _ _ _))

/-- **The unit of the direct sum of the adjunctions `𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]` is induced by a
morphism of kernels**, the one with the components `(1, 0, 0, 1)`. -/
theorem diagSumBaseAdjunction_unit : (diagSumBaseAdjunction hf).unit = (diagDbIso hf).inv ≫
    transformDbMap (preservesDbCoh_diagKernel f hf) (preservesDbCoh_diagCompositeKernel hf 1 (-1))
      (biprod.inl ≫ biprod.inl + biprod.inr ≫ biprod.inr) ≫
        (diagCompositeIso hf 1 (-1) (by simp)).hom := by
  rw [transformDbMap_add, Preadditive.add_comp, Preadditive.comp_add,
    inv_comp_transformDbMap_inl_inl_comp_diagCompositeIso_hom,
    inv_comp_transformDbMap_inr_inr_comp_diagCompositeIso_hom]
  refine congr_arg (· + _) ?_
  ext1
  ext1 A
  exact (Category.id_comp _).trans (congr_arg (_ ≫ ·) (Category.id_comp _).symm)

/-- The component `[1]` of the isomorphism `FourierMukai.IntegralTransform.diagCompositeIso` is
induced by the projection of kernels. -/
theorem diagCompositeIso_hom_comp :
    (diagCompositeIso hf 1 (-1) (by simp)).hom ≫
      Functor.whiskerRight (diagSumBicone hf 1).snd (diagSumBicone hf (-1)).pt ≫
        Functor.whiskerLeft _ (diagSumBicone hf (-1)).fst =
      transformDbMap (preservesDbCoh_diagCompositeKernel hf 1 (-1))
        (preservesDbCoh_diagKernel_shift f hf 1) (biprod.fst ≫ biprod.snd) ≫
          (diagShiftDbIso hf 1).hom ≫ (Functor.rightUnitor _).inv := by
  have h₁ : (diagCompositeIso hf 1 (-1) (by simp)).hom ≫
      Functor.whiskerLeft _ (diagSumBicone hf (-1)).fst =
      transformDbMap (preservesDbCoh_diagCompositeKernel hf 1 (-1)) (preservesDbCoh_diagSum hf 1)
        biprod.fst ≫ (Functor.rightUnitor _).inv :=
    BinaryBicone.isoOfIsBilimit_hom_fst _ _
  have h₂ : Functor.whiskerRight (diagSumBicone hf 1).snd (diagSumBicone hf (-1)).pt ≫
      Functor.whiskerLeft _ (diagSumBicone hf (-1)).fst =
        Functor.whiskerLeft _ (diagSumBicone hf (-1)).fst ≫
          Functor.whiskerRight (diagSumBicone hf 1).snd (𝟭 _) :=
    (Functor.whiskerLeft_comp_whiskerRight _ _).symm
  have h₃ : (Functor.rightUnitor _).inv ≫ Functor.whiskerRight (diagSumBicone hf 1).snd (𝟭 _) =
      (transformDbMap (preservesDbCoh_diagSum hf 1) (preservesDbCoh_diagKernel_shift f hf 1)
        biprod.snd ≫ (diagShiftDbIso hf 1).hom) ≫ (Functor.rightUnitor _).inv := by
    ext A
    exact congr_arg _ ((Category.id_comp _).trans (Category.comp_id _).symm)
  refine (congr_arg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans
    ((congr_arg (· ≫ Functor.whiskerRight (diagSumBicone hf 1).snd (𝟭 _)) h₁).trans
      ((Category.assoc _ _ _).trans ((congr_arg (_ ≫ ·) h₃).trans ?_))))
  exact (congr_arg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
    (congr_arg (· ≫ _) (transformDbMap_comp _ _ _ _ _)))

/-- **If `ζ` is not induced by a morphism of kernels, neither is the unit of the adjunction defined
by `ζ`.** -/
theorem diagSumAdjunction_unit_ne
    (hζ : ∀ w : diagKernel f ⟶ (diagKernel f)⟦(1 : ℤ)⟧, ζ ≠ (diagDbIso hf).inv ≫
      transformDbMap (preservesDbCoh_diagKernel f hf) (preservesDbCoh_diagKernel_shift f hf 1) w ≫
        (diagShiftDbIso hf 1).hom)
    (w : diagKernel f ⟶ diagCompositeKernel f 1 (-1)) :
    (diagSumAdjunction hf ζ).unit ≠ (diagDbIso hf).inv ≫
      transformDbMap (preservesDbCoh_diagKernel f hf)
        (preservesDbCoh_diagCompositeKernel hf 1 (-1)) w ≫
          (diagCompositeIso hf 1 (-1) (by simp)).hom := by
  intro h
  refine hζ (w ≫ biprod.fst ≫ biprod.snd) ?_
  rw [← cancel_mono (Functor.rightUnitor _).inv, ← diagSumAdjunction_unit_comp hf ζ, h]
  refine (Category.assoc _ _ _).trans ((congr_arg ((diagDbIso hf).inv ≫ ·)
    ((Category.assoc _ _ _).trans ((congr_arg (_ ≫ ·) (diagCompositeIso_hom_comp hf)).trans
      ((Category.assoc _ _ _).symm.trans (congr_arg (· ≫ _)
        (transformDbMap_comp _ _ _ _ _)))))).trans ?_)
  simp only [Category.assoc]

end FourierMukai.IntegralTransform
