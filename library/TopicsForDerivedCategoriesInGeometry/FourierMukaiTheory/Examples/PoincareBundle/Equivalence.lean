/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GroupScheme.PoincareSheaf
public import Preliminaries.Tags.Attribute
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Regular
public import SchemeTheory.Varieties.Smooth.Regular
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Autoequivalence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Coherence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.FibreScheme
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.IdealSheafResults
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.RepresentedDiagonal
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.TrivialDualizingSheaf
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.PoincareBundle.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.PoincareBundle.Product
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Twist

/-!
# The transform of the Poincaré bundle of an elliptic curve is an equivalence

Let `A` be an abelian variety of dimension one over an algebraically closed field `k` and `𝒫` the
Poincaré sheaf on `A ×_k A`. As an algebraic space over `k`, `A` is an elliptic fibration in the
sense of [GL26, Reminder 11.2], and `𝒫 ≅ 𝓘_Δ ⊗ p₁^*𝒪(o) ⊗ p₂^*𝒪(o)`. So `Φ_𝒫` is the transform of
the ideal sheaf of the diagonal, preceded and followed by the tensor product with `𝒪(o)`, and is an
equivalence of `D^b_coh(A)` by [GL26, Theorem 1.7].

## Main results

* `DCAG.Examples.isEllipticFibration_of_isAbelianVariety`: `A ⟶ Spec k` is an elliptic
  fibration.
* `DCAG.Examples.nonempty_poincareKernel_iso`: `𝒫` as a twist of `𝓘_Δ`.
* `DCAG.Examples.isEquivalenceOn_transformOver_poincareKernel`: `Φ_𝒫` is an equivalence.

## References

* [GL26], [Lan26k, Example 5.3]

## Tags

elliptic curve, Poincaré bundle, Fourier–Mukai transform
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.Examples.Elliptic DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic

namespace DCAG.Examples

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] BigFppfSite.hasPullbacks_schemes
  Space.preservesLimitsOfShape_walkingCospan_toScheme

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} (hS : B.Contains S) {k : Type u} [Field k]
  (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S) (A : Over (Spec (.of k))) [GrpObj A]
  [AlgebraicGeometry.IsAbelianVariety k A]

/-- The invertible module `𝒪(o)` on `A`, for the unit `o`, as a complex in degree zero on the
algebraic space `A`. -/
def originTwist : D B S hS (schemeSpace (overObject hS hk σ A)) :=
  representedModuleSingle (overObject hS hk σ A)
    (DCAG.Divisors.invertibleSheaf' (DCAG.Groupoids.unitIdeal A))

/-- The invertible module `𝒪(-o)` on `A`, for the unit `o`, as a complex in degree zero on the
algebraic space `A`. -/
def originNegativeTwist : D B S hS (schemeSpace (overObject hS hk σ A)) :=
  representedModuleSingle (overObject hS hk σ A)
    (DCAG.Divisors.negativeTwist' (DCAG.Groupoids.unitIdeal A))

variable (hA : topologicalKrullDim A.left = 1)

include hA in
/-- `𝒪(o) ⊗ 𝒪(-o) ≅ 𝒪` on the algebraic space `A`. -/
theorem nonempty_originTwist_tensor_iso :
    Nonempty (tensorObj (originTwist hS hk σ A) (originNegativeTwist hS hk σ A) ≅
      structureObj (schemeSpace (overObject hS hk σ A))) := by
  obtain ⟨e⟩ := DCAG.Groupoids.isTrivial_invertibleSheaf_tensor_negativeTwist_unitIdeal A hA
  exact ⟨(representedModuleSingleTensorIso (overObject hS hk σ A) _ _
    (DCAG.Groupoids.isInvertible_negativeTwist_unitIdeal A hA)).symm ≪≫
      representedModuleSingleMapIso (overObject hS hk σ A) e ≪≫
      representedModuleSingleUnitIso (overObject hS hk σ A)⟩

include hA in
/-- **An abelian variety of dimension one over a field is an elliptic fibration** over the spectrum
of the field ([GL26, Reminder 11.2]). -/
theorem isEllipticFibration_of_isAbelianVariety :
    IsEllipticFibration (schemeSpaceMap (overHom hS hk σ A)) :=
  have := smooth_of_isAbelianVariety k A
  have : AlgebraicGeometry.IsGorenstein
      ((BigFppfOver.toScheme B S hS).obj (overObject hS hk σ A)) :=
    isGorenstein_of_isRegular _ (isRegular_of_smooth_over_field A.hom)
  have : IsProper ((BigFppfOver.toScheme B S hS).map (overHom hS hk σ A)) :=
    inferInstanceAs (IsProper A.hom)
  isEllipticFibration_schemeSpaceMap (overHom hS hk σ A)
    (isGenusOneCurve_iff.2 ⟨inferInstanceAs (GeometricallyIntegral A.hom), hA,
      genus_eq_one_of_isAbelianVariety A hA⟩)

/-- The ideal sheaf of the diagonal of the scheme `A ×_k A` gives the ideal sheaf of the diagonal of
the algebraic space `A` over `Spec k`. -/
theorem nonempty_squareModule_diagIdeal_iso :
    Nonempty (squareModule hS hk σ A
        (DCAG.Divisors.negativeTwist' (DCAG.Groupoids.diagIdeal A)) ≅
      idealSheaf (schemeSpaceMap (overHom hS hk σ A))) := by
  have hd : AlgebraicGeometry.IsClosedImmersion (lift (𝟙 A) (𝟙 A)).left :=
    inferInstanceAs (AlgebraicGeometry.IsClosedImmersion (pullback.diagonal A.hom))
  have h : (BigFppfOver.toScheme B S hS).map (𝟙 (overObject hS hk σ A)) = (𝟙 A : A ⟶ A).left :=
    CategoryTheory.Functor.map_id _ _
  have hq : IsProperHom (schemeSpaceMap (overHom hS hk σ A)) :=
    (Examples.Elliptic.isProper_yoneda_map_iff (overHom hS hk σ A)).2
      (inferInstanceAs (IsProper A.hom))
  exact nonempty_schemeModule_diagonal_iso (overHom hS hk σ A) hq (squareSpaceIso hS hk σ A)
    (squareSchemeIso hS hk σ A) (pullback.lift (𝟙 _) (𝟙 _) rfl)
    (comp_squareSpaceIso_hom hS hk σ A rfl
      ((pullback.diagonal_fst _).trans (schemeSpaceMap_id _).symm)
      ((pullback.diagonal_snd _).trans (schemeSpaceMap_id _).symm)) (lift (𝟙 A) (𝟙 A)).left
    (map_lift_comp_squareSchemeIso_hom hS hk σ A h h rfl)

include hA in
/-- **The Poincaré kernel is a twist of the ideal sheaf of the diagonal**:
`𝒫 ≅ (p₁^*𝒪(o) ⊗ 𝓘_Δ) ⊗ p₂^*𝒪(o)` in `D(A ×_k A)`, over an algebraically closed field. -/
theorem nonempty_poincareKernel_iso [IsAlgClosed k] :
    Nonempty (poincareKernel hS hk σ A ≅
      twistedKernel _ _ (idealSheaf (schemeSpaceMap (overHom hS hk σ A)))
        (originTwist hS hk σ A) (originTwist hS hk σ A)) := by
  have hL := DCAG.Groupoids.isInvertible_invertibleSheaf_unitIdeal A hA
  have h₁ := DCAG.Groupoids.isInvertible_pullbackOver (fst A A) _ hL
  have h₂ := DCAG.Groupoids.isInvertible_pullbackOver (snd A A) _ hL
  obtain ⟨e⟩ := DCAG.Groupoids.nonempty_poincareSheaf_iso A hA
  obtain ⟨t⟩ := nonempty_squareModule_tensor_iso hS hk σ A _ _ h₂
  obtain ⟨t'⟩ := nonempty_squareModule_tensor_iso hS hk σ A
    (DCAG.Divisors.negativeTwist' (DCAG.Groupoids.diagIdeal A)) _ h₁
  obtain ⟨p⟩ := nonempty_squareModule_fst_iso hS hk σ A _ hL
  obtain ⟨q⟩ := nonempty_squareModule_snd_iso hS hk σ A _ hL
  obtain ⟨d⟩ := nonempty_squareModule_diagIdeal_iso hS hk σ A
  let r := t' ≪≫ ((tensor _).mapIso d).app _ ≪≫ ((tensor _).obj _).mapIso p ≪≫
    ((tensorBraiding _).app _).app _
  rw [poincareKernel_eq]
  exact ⟨squareModuleMapIso hS hk σ A e ≪≫ t ≪≫ ((tensor _).mapIso r).app _ ≪≫
    ((tensor _).obj _).mapIso q⟩

include hA in
/-- The ideal sheaf of the diagonal of `A` over `Spec k` has quasi-coherent cohomology. -/
theorem dqc_idealSheaf_overHom :
    Dqc _ (idealSheaf (schemeSpaceMap (overHom hS hk σ A))) :=
  have hf := isEllipticFibration_of_isAbelianVariety hS hk σ A hA
  Dqc_of_iso (nonempty_diagIdeal_iso _ hf.isProper).some
    (dbCoh_diagIdeal _ hf.isNoetherian_base hf.isProper).dqc

include hA in
/-- The Poincaré kernel has quasi-coherent cohomology. -/
theorem dqc_poincareKernel [IsAlgClosed k] : Dqc _ (poincareKernel hS hk σ A) := by
  obtain ⟨e⟩ := nonempty_poincareKernel_iso hS hk σ A hA
  obtain ⟨t⟩ := nonempty_originTwist_tensor_iso hS hk σ A hA
  have hL := Perfectness.perf_le_dqc _ (perf_of_tensorObj_iso t)
  exact Dqc_of_iso e.symm (dqc_twistedKernel _ _ (dqc_idealSheaf_overHom hS hk σ A hA) hL hL)

include hA in
/-- **[Lan26k, Example 5.3]** (`exm:poincare`), the equivalence: for an elliptic curve `A` over an
algebraically closed field and the Poincaré bundle `𝒫` on `A ×_k A`, the transform `Φ_𝒫` maps
`D^b_coh(A)` into itself and is an equivalence there.

Source statement: "Let $k$ be an algebraically closed field. Suppose $A$ is an elliptic curve over
$k$. Identify $A$ with its dual abelian variety via the principal polarization given by the origin.
Denote by $\mathcal{P}$ the normalized Poincar\'{e} bundle on $A\times_kA$. By \cite{Mukai:1981},
$\Phi_{\mathcal{P}}\colon D^b_{\operatorname{coh}}(A)\to D^b_{\operatorname{coh}}(A)$ is an
equivalence".

An elliptic curve is an abelian variety `A` (AxiomMath's `IsAbelianVariety`, Stacks, Tag 03RO) with
`dim A = 1`; its genus is one by `genus_eq_one_of_isAbelianVariety`. The dual abelian variety does
not occur: `𝒫` is given on `A ×_k A` as `m^*𝒪(o) ⊗ p₁^*𝒪(-o) ⊗ p₂^*𝒪(-o)`
(`DCAG.Groupoids.poincareSheaf`), the inverse image of the normalized Poincaré bundle under the
identification by the principal polarization. The spectrum of `k` lies in the site over a base
scheme `S` by `hk`, with structure morphism `σ`. -/
@[paper Lan26k "exm:poincare"]
theorem isEquivalenceOn_transformOver_poincareKernel [IsAlgClosed k] :
    IsEquivalenceOn (DbCoh (schemeSpace (overObject hS hk σ A)))
      (DbCoh (schemeSpace (overObject hS hk σ A)))
      (transformOver (schemeSpaceMap (overHom hS hk σ A)) (schemeSpaceMap (overHom hS hk σ A))
        (poincareKernel hS hk σ A)) := by
  have hf := isEllipticFibration_of_isAbelianVariety hS hk σ A hA
  obtain ⟨e⟩ := nonempty_poincareKernel_iso hS hk σ A hA
  obtain ⟨t⟩ := nonempty_originTwist_tensor_iso hS hk σ A hA
  have hY := hf.isNoetherian_source.1
  exact isEquivalenceOn_transformOver_of_iso _ _ e.symm
    (isEquivalenceOn_transformOver_twistedKernel _ _ hY hY hf.isProper
      (dqc_idealSheaf_overHom hS hk σ A hA) t t
      (isEquivalenceOn_transformOver_idealSheaf _ hf))

end DCAG.Examples
