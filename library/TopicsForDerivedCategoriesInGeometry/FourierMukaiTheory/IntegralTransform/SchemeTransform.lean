/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BoundedCoherentScheme
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Linear
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.IsoTransport
public import TriangulatedCategories.Basic

/-!
# Integral transforms between spaces represented by schemes

Let `X₁`, `X₂` be algebraic spaces over a space `Z` over a scheme `P` over `Spec k`, for a
commutative ring `k`, isomorphic over `P` to Noetherian schemes `T₁`, `T₂`. An integral transform
over `Z` that restricts to an equivalence `D^b_coh(X₁) ⥤ D^b_coh(X₂)` gives a `k`-linear equivalence
`D^b_coh(T₁) ⥤ D^b_coh(T₂)` of triangulated categories, where `D^b_coh` of a scheme is taken on its
Zariski site.

## Main results

* `DCAG.IntegralTransform.exists_linear_equivalence_boundedCoherentDerived`: the equivalence
  of `D^b_coh` of the two schemes.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.CategoricalPreliminaries DCAG.Openness

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An integral transform over `Z` that is an equivalence on `D^b_coh` stays one, with the kernel
pulled back, when the two spaces are replaced by isomorphic ones. -/
theorem isEquivalenceOn_transformOver_of_iso {X₁ X₂ Y₁ Y₂ Z : AlgebraicSpaces B S hS}
    (g₁ : X₁ ⟶ Z) (g₂ : X₂ ⟶ Z) (e₁ : Y₁ ≅ X₁) (e₂ : Y₂ ≅ X₂) (K : D B S hS (pullback g₁ g₂))
    (hK : IsEquivalenceOn (DbCoh X₁) (DbCoh X₂) (transformOver g₁ g₂ K)) :
    IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver (e₁.hom ≫ g₁) (e₂.hom ≫ g₂)
      ((pull (pullback.map (e₁.hom ≫ g₁) (e₂.hom ≫ g₂) g₁ g₂ e₁.hom e₂.hom (𝟙 Z)
        (Category.comp_id _) (Category.comp_id _))).obj K)) :=
  (fFOrEquivOn_true _ _ _).mp <| fFOrEquivOn_spanTransform_of_iso true (fun X ↦ DbCoh X)
    (fun _ ↦ inferInstance) (fun i _ hE ↦ dbCoh_pull_iso i hE) (pullback.fst g₁ g₂)
    (pullback.snd g₁ g₂) K _ _ _ e₁ e₂ (asIso (pullback.map (e₁.hom ≫ g₁)
      (e₂.hom ≫ g₂) g₁ g₂ e₁.hom e₂.hom (𝟙 Z) (Category.comp_id _) (Category.comp_id _)))
    (by simp) (by simp) (Iso.refl _) ((fFOrEquivOn_true _ _ _).mpr hK)

/-- **An integral transform that is an equivalence on `D^b_coh` gives a `k`-linear equivalence of
triangulated categories between `D^b_coh` of schemes.** Here `k` is a commutative ring, `X₁`, `X₂`
are algebraic spaces over a space `Z` over a scheme `P` over `Spec k`, isomorphic over `P` to the
Noetherian schemes `T₁`, `T₂`, and the transform has its kernel on `X₁ ×_Z X₂`. -/
theorem exists_linear_equivalence_boundedCoherentDerived (k : Type u) [CommRing k]
    {P : BigFppfOver B S hS} (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k))
    {T₁ T₂ : BigFppfOver B S hS} [IsNoetherian ((BigFppfOver.toScheme B S hS).obj T₁)]
    [IsNoetherian ((BigFppfOver.toScheme B S hS).obj T₂)] (q₁ : T₁ ⟶ P) (q₂ : T₂ ⟶ P)
    {X₁ X₂ Z : AlgebraicSpaces B S hS} (g₁ : X₁ ⟶ Z) (g₂ : X₂ ⟶ Z) (h : Z ⟶ schemeSpace P)
    (e₁ : schemeSpace T₁ ≅ X₁) (e₂ : schemeSpace T₂ ≅ X₂)
    (he₁ : e₁.hom ≫ g₁ ≫ h = schemeSpaceMap q₁) (he₂ : e₂.hom ≫ g₂ ≫ h = schemeSpaceMap q₂)
    (K : D B S hS (pullback g₁ g₂))
    (hK : IsEquivalenceOn (DbCoh X₁) (DbCoh X₂) (transformOver g₁ g₂ K)) :
    ∃ (Φ : BoundedCoherentDerived ((BigFppfOver.toScheme B S hS).obj T₁) ⥤
        BoundedCoherentDerived ((BigFppfOver.toScheme B S hS).obj T₂)) (_ : Φ.CommShift ℤ),
      Φ.IsTriangulated ∧ Φ.IsEquivalence ∧
        (letI : Linear k ((BigFppfOver.toScheme B S hS).obj T₁).Modules :=
          AlgebraicGeometry.modulesLinear k (Over.mk ((BigFppfOver.toScheme B S hS).map q₁ ≫ p))
         letI : Linear k ((BigFppfOver.toScheme B S hS).obj T₂).Modules :=
          AlgebraicGeometry.modulesLinear k (Over.mk ((BigFppfOver.toScheme B S hS).map q₂ ≫ p))
         Φ.Linear k) := by
  obtain ⟨hF, _⟩ :=
    isEquivalenceOn_iff_exists.1 (isEquivalenceOn_transformOver_of_iso g₁ g₂ e₁ e₂ K hK)
  set F := transformOver (e₁.hom ≫ g₁) (e₂.hom ≫ g₂) _
  let Ψ := (DbCoh (schemeSpace T₂)).lift ((DbCoh (schemeSpace T₁)).ι ⋙ F)
    fun E ↦ hF E.obj E.property
  let _ : Ψ.CommShift ℤ := ObjectProperty.commShiftLift _ _ _
  have : Ψ.IsTriangulated := ObjectProperty.isTriangulated_lift _ _ _
  let E := (boundedCoherentAssociated T₂).asEquivalence
  let _ : E.functor.CommShift ℤ := instCommShiftBoundedCoherentAssociated T₂
  have : E.functor.IsTriangulated := isTriangulated_boundedCoherentAssociated T₂
  let _ : E.inverse.CommShift ℤ := E.toAdjunction.rightAdjointCommShift ℤ
  have : E.toAdjunction.CommShift ℤ := E.toAdjunction.commShift_of_leftAdjoint ℤ
  have : E.inverse.IsTriangulated := E.toAdjunction.isTriangulated_rightAdjoint
  refine ⟨boundedCoherentAssociated T₁ ⋙ Ψ ⋙ E.inverse, inferInstance, inferInstance,
    inferInstance, ?_⟩
  let _ : Linear k ((BigFppfOver.toScheme B S hS).obj T₁).Modules :=
    AlgebraicGeometry.modulesLinear k (Over.mk ((BigFppfOver.toScheme B S hS).map q₁ ≫ p))
  let _ : Linear k ((BigFppfOver.toScheme B S hS).obj T₂).Modules :=
    AlgebraicGeometry.modulesLinear k (Over.mk ((BigFppfOver.toScheme B S hS).map q₂ ≫ p))
  let _ := modulesLinearOver k p (schemeSpaceMap q₁)
  let _ := modulesLinearOver k p (schemeSpaceMap q₂)
  have := linear_boundedCoherentAssociated T₁ k p q₁
  have : E.functor.Linear k := linear_boundedCoherentAssociated T₂ k p q₂
  have : F.Linear k := linear_spanTransform k p _ _ _ _ (by
    simpa only [Category.assoc, he₁, he₂] using
      pullback.condition_assoc (f := e₁.hom ≫ g₁) (g := e₂.hom ≫ g₂) h) _
  have : Ψ.Linear k := ObjectProperty.linear_lift _ _ _ k
  infer_instance

end DCAG.IntegralTransform
