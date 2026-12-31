/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.TorDimensionLocus

/-!
# Flat base change of `(-)^×` for projective space

For a flat morphism `t : T' ⟶ T` of affine Noetherian schemes, the base change map
`Lu^*p^× ⟶ p'^×Lt^*` of the square of the projections `p : ℙⁿ_T ⟶ T` and `p' : ℙⁿ_{T'} ⟶ T'` is an
isomorphism.  It is an instance of [Nee23, Theorem 6.10], with the whole of `ℙⁿ_{T'}` as the open
subspace.  For the affine line over a field, `t` is not an isomorphism.

## Main results

* `DCAG.Examples.isIso_upperTimesBaseChange_app_projectiveSpace`
* `DCAG.Examples.exists_isFlat_not_isIso`

## References

* [Nee23, Theorem 6.10]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.Duality

namespace DCAG.Examples

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {T T' : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj T')]

/-- The square of the projections `ℙⁿ_{T'} ⟶ T'` and `ℙⁿ_T ⟶ T` over `t : T' ⟶ T` is cartesian, as a
square of algebraic spaces. -/
theorem isPullback_representedSpaceMap_projectiveSpaceSiteMap (n : ℕ) (t : T' ⟶ T) :
    IsPullback (representedSpaceMap B S hS (projectiveSpaceSiteMap n T t))
      (representedSpaceMap B S hS (projectiveSpaceSiteHom n T'))
      (representedSpaceMap B S hS (projectiveSpaceSiteHom n T)) (representedSpaceMap B S hS t) :=
  IsPullback.of_map_of_faithful (F := ObjectProperty.ι _)
    ((isPullback_projectiveSpaceSiteMap n T t).map yoneda)

variable (n : ℕ)
  [AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
  [AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T')]

/-- The projection of projective space over an affine Noetherian scheme is quasi-compact and
quasi-separated, as a morphism of algebraic spaces. -/
theorem isQcqsHom_projectiveSpaceSiteHom :
    IsQcqsHom (representedSpaceMap B S hS (projectiveSpaceSiteHom n T)) := by
  have hTN := isNoetherian_yoneda_of_isNoetherian T
  have hP := BaseChange.isNoetherianSpace_of_isProperHom
    (representedSpaceMap B S hS (projectiveSpaceSiteHom n T))
    hTN (isSmooth_isProper_projectiveSpaceSiteHom n T).2
  exact isQcqsHom_of_qcqs _ hP.1 hP.2.1 hTN.2.1

/-- **Flat base change for projective space**: for `t : T' ⟶ T` flat between affine Noetherian
schemes, the base change map `Lu^*p^×E ⟶ p'^×Lt^*E` of the projections of `ℙⁿ_T` and `ℙⁿ_{T'}` is an
isomorphism for every `E ∈ D_qc(T)`. -/
theorem isIso_upperTimesBaseChange_app_projectiveSpace (t : T' ⟶ T)
    (ht : IsFlat B S hS (representedSpaceMap B S hS t).hom)
    (E : (Dqc (representedSpace T)).FullSubcategory) :
    IsIso ((upperTimesBaseChange (isPullback_representedSpaceMap_projectiveSpaceSiteMap n t)
      (isQcqsHom_projectiveSpaceSiteHom n) (isNoetherian_yoneda_of_isNoetherian T').1
      (isNoetherian_yoneda_of_isNoetherian T').2.1 ht).app E) := by
  have h := (baseChange_of_isOpenImmersion
    (isPullback_representedSpaceMap_projectiveSpaceSiteMap n t)
    (isQcqsHom_projectiveSpaceSiteHom n) (isSmooth_isProper_projectiveSpaceSiteHom n T).2
    (isNoetherian_yoneda_of_isNoetherian T)
    (isNoetherian_yoneda_of_isNoetherian T') ht (𝟙 _)
    (isOpenImmersion_of_isIso B S hS _) (by
      rw [Category.id_comp]
      exact HasFiniteTorDimension.of_isFlat
        (isFlat_of_isSmooth B S hS _ (isSmooth_isProper_projectiveSpaceSiteHom n T').1))).1 E
  exact (NatIso.isIso_map_iff (pullQcIdIso _) _).1 h

/-- The affine line over a field `k`, in a big fppf site: a flat morphism `𝔸¹_k ⟶ Spec k` of affine
Noetherian schemes which is not an isomorphism. -/
theorem exists_isFlat_not_isIso (k : Type u) [Field k] :
    ∃ (B : BigFppfSite.{u}) (hS : B.Contains (Spec (.of k)))
      (T T' : BigFppfOver B _ hS) (t : T' ⟶ T),
      IsAffine ((BigFppfOver.toScheme B _ hS).obj T) ∧
        AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B _ hS).obj T) ∧
        IsAffine ((BigFppfOver.toScheme B _ hS).obj T') ∧
        AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B _ hS).obj T') ∧
        IsFlat B _ hS (representedSpaceMap B _ hS t).hom ∧ ¬ IsIso t := by
  let φ : CommRingCat.of k ⟶ CommRingCat.of (Polynomial k) := CommRingCat.ofHom Polynomial.C
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing {Spec (.of k), Spec (.of (Polynomial k))}
  have hS : B.Contains (Spec (.of k)) := hB _ (by simp)
  let t : siteObject B _ hS (hB (Spec (.of (Polynomial k))) (by simp)) (Spec.map φ) ⟶
      siteObject B _ hS hS (𝟙 _) :=
    Over.homMk (ObjectProperty.homMk (Spec.map φ)) (ObjectProperty.hom_ext _ (Category.comp_id _))
  have hφ : Flat (Spec.map φ) := Flat.SpecMap_iff.2
    (RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat k (Polynomial k))))
  refine ⟨B, hS, _, _, t, inferInstanceAs (IsAffine (Spec _)),
    inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec (.of k))),
    inferInstanceAs (IsAffine (Spec _)),
    inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec (.of (Polynomial k)))),
    (holdsOnEveryEtaleChart_yoneda_map_iff B _ hS Flat.isEtaleLocalOnSourceAndTarget t).2 hφ,
    fun h ↦ ?_⟩
  have h₁ : IsIso (Spec.map φ) := inferInstanceAs (IsIso ((BigFppfOver.toScheme B _ hS).map t))
  obtain ⟨a, ha⟩ := (isIso_SpecMap_iff.1 h₁).2 Polynomial.X
  exact Polynomial.X_ne_C a ha.symm

end DCAG.Examples
