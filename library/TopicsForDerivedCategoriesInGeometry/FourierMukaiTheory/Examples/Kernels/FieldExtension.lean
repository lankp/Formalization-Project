/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Kernels.ProjectiveBundle
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.FieldBase
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Basic
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Kernels.Equivalence
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonSmoothCubic
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.ProjectiveBundleZeroKernel
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Schemes.ProjectiveDualNumbers
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.FourierMukaiKernel
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.GraphKernel
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.ZeroKernel

/-!
# Two kernels after finite separable extensions of the base field

Let `Y` be a proper algebraic space over a field `k`, and `L` a finite separable extension of `k`.

* For the kernel of the identity functor, `Φ_{K_L}^sg` is an equivalence for every `L`.
* For the zero kernel and `Y` not regular, `Φ_{0_L}^sg` is an equivalence for no `L`.

The projective space `ℙ^r` over `k[ε]` is proper over `k`, and its singularity category is not zero.

## Main results

* `DCAG.Examples.isEquivalence_extensionTransformSg_diagKernel`
* `DCAG.Examples.not_isEquivalence_extensionTransformSg_of_isZero`
* `DCAG.Examples.extensionTransformSg_projectiveSpaceObject`: both for `ℙ^r` over `k[ε]`.

### Hypotheses shown to hold together

* [Lan26g, Corollaries 1.7 and 6.3]: kernels over a field that satisfy all three conditions, and
  kernels that satisfy none, for a space whose singularity category is not zero.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open scoped ZeroObject DualNumber
open DCAG.IntegralTransform DCAG.RelativelyPerfect
open DCAG.BaseChange (properRightAdjointKernel)

namespace DCAG.Examples

open SingularityCategory AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The internal Hom of `D_qc(X)` out of a zero object is zero. -/
theorem isZero_qcHom_obj {X : AlgebraicSpaces B S hS} {Q : D B S hS X ⥤ (Dqc X).FullSubcategory}
    (adj : (Dqc X).ι ⊣ Q) {K : (Dqc X).FullSubcategory} (hK : IsZero K.obj)
    (E : (Dqc X).FullSubcategory) : IsZero ((qcHom adj K).obj E) := by
  have h : IsZero ((tensorQcRight K).obj ((qcHom adj K).obj E)) :=
    IsZero.of_full_of_faithful_of_isZero (Dqc X).ι _ (isZero_tensorObj_right _ hK)
  rw [IsZero.iff_id_eq_zero]
  exact ((tensorQcRightQcHomAdj adj K).homEquiv _ _).symm.injective (h.eq_of_src _ _)

/-- The kernel of the right adjoint of the zero functor is zero. -/
theorem isZero_properRightAdjointKernel
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) {K : (Dqc (pullback f₁ f₂)).FullSubcategory}
    (hK : IsZero K.obj) :
    IsZero (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ K).obj :=
  (Dqc (pullback f₁ f₂)).ι.map_isZero (isZero_qcHom_obj adjZ hK _)

variable {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)

section General

variable {Y : AlgebraicSpaces B S hS}
  {f : Y ⟶ fieldSpace hS hk σ} (hf : IsProperHom f) (hfl : IsFlatHom f)

/-- Let `f : Y ⟶ Spec k` be proper and `K` the kernel of the identity functor.  For every finite
separable extension `L` of `k` the functor `Φ_{K_L}^sg` is an equivalence. -/
theorem isEquivalence_extensionTransformSg_diagKernel (hK : DbCoh _ (diagKernel f))
    (h₁ : IsRelPerfOverFst f f (diagKernel f)) (h₂ : IsRelPerfOverSnd f f (diagKernel f))
    (L : Type u) [Field L] [Algebra k L] [Module.Finite k L] [Algebra.IsSeparable k L] :
    (extensionTransformSg hk σ f f hf hfl hf hfl hK h₁ h₂ L).IsEquivalence := by
  have hS' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
  have hP := BaseChange.isNoetherianSpace_of_isProperHom _
    (BaseChange.isNoetherianSpace_of_isProperHom _ hS' hf)
      (BaseChange.isProperHom_fst (f₁ := f) hf)
  let adjZ := coheratorAdj (pullback f f) hP.1 hP.2.1
  obtain ⟨_, -, hR⟩ := isRelPerfOver_diagKernel hS' hf adjZ
  obtain ⟨e⟩ := nonempty_transformSg_diagKernel_iso hS' hf hK h₁ h₂
  have h := ((tfae_isEquivalence_transformSg_extension hk σ f f hf hfl hf hfl ⟨_, hK.1.2⟩ hK h₁ h₂
    adjZ hR.1 hR.2).out 1 2).1 (Functor.isEquivalence_of_iso e.symm)
  exact h L

/-- Let `f : Y ⟶ Spec k` be proper with `Y` not regular, and `K` a zero object.  For no finite
separable extension `L` of `k` is the functor `Φ_{K_L}^sg` an equivalence. -/
theorem not_isEquivalence_extensionTransformSg_of_isZero (hY : ¬ IsRegularSpace Y)
    {K : D B S hS (pullback f f)} (h₀ : IsZero K) (L : Type u) [Field L] [Algebra k L]
    [Module.Finite k L] [Algebra.IsSeparable k L] :
    ¬ (extensionTransformSg hk σ f f hf hfl hf hfl (dbCoh_of_isZero h₀)
      (isRelativelyPerfect_of_isZero _ h₀) (isRelativelyPerfect_of_isZero _ h₀)
        L).IsEquivalence := by
  intro h
  have hS' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
  have hP := BaseChange.isNoetherianSpace_of_isProperHom _
    (BaseChange.isNoetherianSpace_of_isProperHom _ hS' hf)
      (BaseChange.isProperHom_fst (f₁ := f) hf)
  let adjZ := coheratorAdj (pullback f f) hP.1 hP.2.1
  have hK := dbCoh_of_isZero h₀
  have hR := isZero_properRightAdjointKernel hS' hf hf adjZ (K := ⟨K, hK.1.2⟩) h₀
  have t := (tfae_isEquivalence_transformSg_extension hk σ f f hf hfl hf hfl ⟨K, hK.1.2⟩ hK
    (isRelativelyPerfect_of_isZero _ h₀) (isRelativelyPerfect_of_isZero _ h₀) adjZ
    (isRelativelyPerfect_of_isZero _ hR) (isRelativelyPerfect_of_isZero _ hR)).out 1 3
  exact hY ((isEquivalence_transformSg_iff_of_isZero f f hS' hf hf hK _ _ h₀).1
    (t.2 ⟨L, _, _, inferInstance, inferInstance, h⟩)).1

end General

/-- Let `Y` be the projective space `ℙ^r` over `k[ε]`, as a proper scheme over `k`.  Its singularity
category is not zero.  For every finite separable extension `L` of `k` the functor of the base
change to `L` is an equivalence for the kernel of the identity functor, and not for the zero
kernel. -/
theorem extensionTransformSg_projectiveSpaceObject (r : ℕ) :
    let f := projectiveSpaceHom hS hk σ r ≫ overFieldHom hS hk σ (dualNumberHom k)
    let h₀ := isZero_zero (D B S hS (pullback f f))
    ∃ (hf : IsProperHom f) (hfl : IsFlatHom f) (hK : DbCoh _ (diagKernel f))
      (h₁ : IsRelPerfOverFst f f (diagKernel f)) (h₂ : IsRelPerfOverSnd f f (diagKernel f)),
      (∃ A : Dsg (yonedaSpace B S hS (projectiveBundleObject (dualNumberObject hS hk σ)
        (freeBundle hS hk σ r))), ¬ IsZero A) ∧
      ∀ (L : Type u) [Field L] [Algebra k L] [Module.Finite k L] [Algebra.IsSeparable k L],
        (extensionTransformSg hk σ f f hf hfl hf hfl hK h₁ h₂
            L).IsEquivalence ∧
          ¬ (extensionTransformSg hk σ f f hf hfl hf hfl (dbCoh_of_isZero h₀)
            (isRelativelyPerfect_of_isZero _ h₀) (isRelativelyPerfect_of_isZero _ h₀)
              L).IsEquivalence := by
  intro f h₀
  obtain ⟨hf, hY⟩ := isProperHom_projectiveSpaceObject_and_not_isRegularSpace (hS := hS) hk σ r
  have hfl : IsFlatHom f :=
    isFlatHom_comp _ _ (isFlatHom_overFieldHom hk σ (dualNumberHom k))
      (isFlatHom_projectiveBundleHom _ _ (fiberRank_freeBundle_ne_zero hk σ r))
  have h := Invariance.IsFourierMukaiKernel.diagKernel
    (isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)) hf
  have h' := isRelPerfOver_of_isFourierMukaiKernel
    (isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)) hf hf h
  exact ⟨hf, hfl, h.dbCoh, h'.1, h'.2, exists_dsg_projectiveSpace_not_isZero hk σ r, fun L ↦
    ⟨isEquivalence_extensionTransformSg_diagKernel hk σ hf hfl h.dbCoh h'.1 h'.2 L,
      not_isEquivalence_extensionTransformSg_of_isZero hk σ hf hfl hY h₀ L⟩⟩

end DCAG.Examples
