/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackFlat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.Basic
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ClosedPoints
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AffineOverAffineFpqcDescent
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClopenLiftOverHenselianPair
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
import SchemeTheory.TopologiesOnSchemes.Fppf.ContainingSet
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.AdjointBaseChange
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.AdjointKernels
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeAdjointKernel
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeBaseChange
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.RelativelyPerfectFree

/-!
# Fourier–Mukai partners and extensions of the field

Let $k'/k$ be an extension of fields, and let $Y_1$ and $Y_2$ be proper schemes over $k$ that are
Fourier–Mukai partners given by $E \in D^b_{\mathrm{coh}}(Y_1 \times_k Y_2)$.  Then
$Y_1 \times_k \operatorname{Spec}(k')$ and $Y_2 \times_k \operatorname{Spec}(k')$ are proper over
$k'$ and Fourier–Mukai partners given by $\mathbf{L}(t')^*E$, where $t'$ is the projection to
$Y_1 \times_k Y_2$.

## Main results

* `DCAG.FieldKernels.isPartnerKernel_baseChange`.

## Implementation notes

The base change of equivalences, [GL26, Proposition 10.12], is a statement about algebraic spaces on
a big fppf site.  It is applied to the spaces represented by the schemes, on a site that contains
them.

## References

* [GL26], Remark 2.6 and Proposition 10.12
* [Stacks] Stacks Project, Tag 01W4
-/

public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver
open DCAG.AlgebraicSpace DCAG.BaseChange DCAG.IntegralTransform
open DCAG.CategoricalPreliminaries DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

namespace DCAG.FieldKernels

/-- For morphisms of finite type to `P` and a Noetherian scheme `Q` over `P`, the fibre product over
`Q` of the two base changes is Noetherian. -/
private theorem isNoetherian_pullback_snd {Y₁ Y₂ P Q : Scheme.{u}} (f₁ : Y₁ ⟶ P) (f₂ : Y₂ ⟶ P)
    (t : Q ⟶ P) [AlgebraicGeometry.IsNoetherian Q] [LocallyOfFiniteType f₁] [QuasiCompact f₁]
    [LocallyOfFiniteType f₂] [QuasiCompact f₂] :
    AlgebraicGeometry.IsNoetherian (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)) :=
  have : AlgebraicGeometry.IsNoetherian (pullback f₂ t) :=
    isNoetherian_of_locallyOfFiniteType (pullback.snd f₂ t)
  isNoetherian_of_locallyOfFiniteType (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))

section Site

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A flat morphism of schemes in the site is flat as a morphism of algebraic spaces. -/
private theorem isFlatHom_schemeSpaceMap {U V : BigFppfOver B S hS} (φ : U ⟶ V)
    [h : Flat ((toScheme B S hS).map φ)] : IsFlatHom (schemeSpaceMap φ) :=
  (holdsOnEveryEtaleChart_yoneda_map_iff (B := B) (S := S) (hS := hS)
    isEtaleLocalOnSourceAndTarget_flat φ).2 h

/-- The morphism `cubeMap` of a flat base change is flat. -/
private theorem isFlatHom_cubeMap {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') {t : T ⟶ S'} (ht : IsFlatHom t) : IsFlatHom (cubeMap f₁ f₂ t) :=
  (isFlat_isStableUnderBaseChange B S hS).of_isPullback (isPullback_cubeMap_fst f₁ f₂ t).flip
    ((isFlat_isStableUnderBaseChange B S hS).of_isPullback (IsPullback.of_hasPullback f₁ t).flip ht)

/-- Let `K` be in `D^b_coh`, relatively perfect over both factors and inducing an equivalence on
`D^b_coh`, for spaces proper and flat over a Noetherian space.  After a base change along a flat
quasi-affine morphism from a Noetherian space the pullback of `K` is in `D^b_coh` and induces an
equivalence on `D_qc`: [GL26, Proposition 10.12 and Remark 2.6]. -/
private theorem dbCoh_and_isEquivalenceOn_dqc_fibreTransform
    {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'} {t : T ⟶ S'}
    (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : AlgebraicSpace.IsQuasiAffineHom t) (htfl : IsFlatHom t)
    {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K)
    (hΦ : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) :
    DbCoh _ (baseChangeKernel f₁ f₂ t K) ∧
      IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t K) := by
  have hK' : DbCoh _ (baseChangeKernel f₁ f₂ t K) := dbCoh_pull (isFlatHom_cubeMap f₁ f₂ htfl) hK
  have hΦ' := Equivalence.ascent_dbCoh_quasiAffine f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ ht _ hK.1.2
    hK.2 h₁ h₂ true hΦ
  have hq₁ : IsProperHom (pullback.snd f₁ t) := isProperHom_snd hf₁
  have hq₂ : IsProperHom (pullback.snd f₂ t) := isProperHom_snd hf₂
  have hZ₂ := isNoetherianSpace_of_isProperHom _ hT hq₂
  have hV := isNoetherianSpace_of_isProperHom (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
    hZ₂ (isProperHom_snd hq₁)
  exact ⟨hK', ((Invariance.isEquivalenceOn_transformOver_tfae _ _
    (isNoetherianSpace_of_isProperHom _ hT hq₁) hZ₂ hq₁ hq₂
    (dminusCoh_of_isPseudoCoherent hV hK'.1.2 hK'.2)).out 1 3).2 hΦ'⟩

variable {T₁ T₂ P Q : BigFppfOver B S hS} (f₁ : T₁ ⟶ P) (f₂ : T₂ ⟶ P) (t : Q ⟶ P)

/-- Fourier–Mukai partners proper and flat over a Noetherian affine scheme `P` remain partners after
the base change to a Noetherian affine scheme `Q` flat over `P`, for schemes of a big fppf site. -/
private theorem isPartnerKernel_siteCubeMap
    [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj P)]
    [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj Q)]
    [AlgebraicGeometry.IsAffine ((toScheme B S hS).obj P)]
    [AlgebraicGeometry.IsAffine ((toScheme B S hS).obj Q)]
    [AlgebraicGeometry.IsProper ((toScheme B S hS).map f₁)] [Flat ((toScheme B S hS).map f₁)]
    [AlgebraicGeometry.IsProper ((toScheme B S hS).map f₂)] [Flat ((toScheme B S hS).map f₂)]
    [Flat ((toScheme B S hS).map t)]
    {E : DerivedCategory (pullback ((toScheme B S hS).map f₁) ((toScheme B S hS).map f₂)).Modules}
    (hE : IsPartnerKernel ((toScheme B S hS).map f₁) ((toScheme B S hS).map f₂) E) :
    IsPartnerKernel ((toScheme B S hS).map (fibreProductSnd f₁ t))
      ((toScheme B S hS).map (fibreProductSnd f₂ t))
      ((derivedPullbackModules ((toScheme B S hS).map (siteCubeMap f₁ f₂ t))).obj E) := by
  have ht : AlgebraicSpace.IsQuasiAffineHom (schemeSpaceMap t) :=
    AlgebraicSpace.isQuasiAffineHom_of_isAffineHom _
      (isAffineHom_of_isAffineSpace_source_of_isAffineSpace_target B S hS B.contains_terminal _
        (isAffineSpace_yoneda B S hS Q ‹_›) (isAffineSpace_yoneda B S hS P ‹_›))
  have : AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj T₁) :=
    isNoetherian_of_locallyOfFiniteType ((toScheme B S hS).map f₁)
  have : AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj T₂) :=
    isNoetherian_of_locallyOfFiniteType ((toScheme B S hS).map f₂)
  have : AlgebraicGeometry.IsNoetherian
      (pullback ((toScheme B S hS).map f₁) ((toScheme B S hS).map f₂)) :=
    isNoetherian_of_locallyOfFiniteType (pullback.fst _ _)
  have : AlgebraicGeometry.IsNoetherian (pullback ((toScheme B S hS).map (fibreProductSnd f₁ t))
      ((toScheme B S hS).map (fibreProductSnd f₂ t))) :=
    isNoetherian_pullback_snd ((toScheme B S hS).map f₁) ((toScheme B S hS).map f₂)
      ((toScheme B S hS).map t)
  have hEq := hE.isQCohAll
  obtain ⟨h₁, h₂⟩ := hE.isRelativelyPerfectOver
  obtain ⟨hK, hΦ⟩ := dbCoh_and_isEquivalenceOn_dqc_fibreTransform
    (isNoetherian_yoneda_of_isNoetherian P) (isNoetherian_yoneda_of_isNoetherian Q)
    ((Space.isProper_yoneda_map_iff B S hS f₁).2 ‹_›) (isFlatHom_schemeSpaceMap f₁)
    ((Space.isProper_yoneda_map_iff B S hS f₂).2 ‹_›) (isFlatHom_schemeSpaceMap f₂) ht
    (isFlatHom_schemeSpaceMap t) ((dbCoh_schemeKernel_iff f₁ f₂ E hEq).2 hE.1)
    ((isRelativelyPerfect_pull_schemeAssociated_iff (fibreProductFst f₁ f₂) _
      (schemeSpaceFibreProductIso_inv_fst f₁ f₂) hEq).2 h₁)
    ((isRelativelyPerfect_pull_schemeAssociated_iff (fibreProductSnd f₁ f₂) _
      (schemeSpaceFibreProductIso_inv_snd f₁ f₂) hEq).2 h₂)
    ((isEquivalenceOn_transformOver_schemeKernel_iff f₁ f₂ E hEq).2
      hE.isEquivalenceOn_boundedCoherentDerived)
  exact ⟨(dbCoh_baseChangeKernel_schemeKernel_iff f₁ f₂ t E hEq).1 hK,
    (isEquivalenceOn_dqc_fibreTransform_schemeKernel_iff f₁ f₂ t E hEq).1 hΦ⟩

end Site

variable {k : Type u} [Field k] (k' : Type u) [Field k'] [Algebra k k']

/-- **Lemma 5.18** (`lem:closure`).

Source statement: "Let $k$ be a field.  Choose an extension field $k^\prime$ of $k$.  Suppose $Y_1$
and $Y_2$ are proper schemes over $k$ which are Fourier--Mukai partners given by
$E\in D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$.  Denote by
$t^\prime\colon (Y_1 \times_k Y_2) \times_k \operatorname{Spec}(k^\prime) \to Y_1 \times_k Y_2$ the
projection.  Then $Y_1 \times_k \operatorname{Spec}(k^\prime)$ and
$Y_2 \times_k \operatorname{Spec}(k^\prime)$ are proper schemes over $k^\prime$ which are
Fourier--Mukai partners given by $\mathbf{L}(t^\prime)^\ast E$."

The source of `t'` is written as the fibre product of `Y₁ ×ₖ Spec k'` and `Y₂ ×ₖ Spec k'` over `k'`,
and `t'` is `productBaseChangeProj`. -/
@[paper Lan26n "lem:closure"]
theorem isPartnerKernel_baseChange {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
    (f₂ : Y₂ ⟶ Spec (.of k)) [IsProper f₁] [IsProper f₂]
    (E : DerivedCategory (pullback f₁ f₂).Modules) (hE : IsPartnerKernel f₁ f₂ E) :
    IsProper (pullback.snd f₁ (fieldExtensionMap k k')) ∧
      IsProper (pullback.snd f₂ (fieldExtensionMap k k')) ∧
      IsPartnerKernel (pullback.snd f₁ (fieldExtensionMap k k'))
        (pullback.snd f₂ (fieldExtensionMap k k'))
        ((derivedPullbackModules (productBaseChangeProj k' f₁ f₂)).obj E) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing.{u}
    {Spec (.of k), Spec (.of k'), Y₁, Y₂}
  have hS : B.Contains (Spec (.of k)) := hB _ (by simp)
  let P := siteObject B _ hS hS (𝟙 _)
  let F₁ : siteObject B _ hS (hB Y₁ (by simp)) f₁ ⟶ P :=
    Over.homMk (ObjectProperty.homMk f₁) (ObjectProperty.hom_ext _ (Category.comp_id f₁))
  let F₂ : siteObject B _ hS (hB Y₂ (by simp)) f₂ ⟶ P :=
    Over.homMk (ObjectProperty.homMk f₂) (ObjectProperty.hom_ext _ (Category.comp_id f₂))
  let Q := siteObject B _ hS (hB (Spec (.of k')) (by simp)) (fieldExtensionMap k k')
  let t : Q ⟶ P := Over.homMk (ObjectProperty.homMk (fieldExtensionMap k k'))
    (ObjectProperty.hom_ext _ (Category.comp_id _))
  have : AlgebraicGeometry.IsNoetherian ((toScheme B _ hS).obj P) :=
    inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec (.of k)))
  have : AlgebraicGeometry.IsNoetherian ((toScheme B _ hS).obj Q) :=
    inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec (.of k')))
  have : IsAffine ((toScheme B _ hS).obj P) := inferInstanceAs (IsAffine (Spec (.of k)))
  have : IsAffine ((toScheme B _ hS).obj Q) := inferInstanceAs (IsAffine (Spec (.of k')))
  have : AlgebraicGeometry.IsProper ((toScheme B _ hS).map F₁) := ‹AlgebraicGeometry.IsProper f₁›
  have : AlgebraicGeometry.IsProper ((toScheme B _ hS).map F₂) := ‹AlgebraicGeometry.IsProper f₂›
  have : Flat ((toScheme B _ hS).map F₁) := inferInstanceAs (Flat f₁)
  have : Flat ((toScheme B _ hS).map F₂) := inferInstanceAs (Flat f₂)
  have : Flat ((toScheme B _ hS).map t) := inferInstanceAs (Flat (fieldExtensionMap k k'))
  have ht : (toScheme B _ hS).map (siteCubeMap F₁ F₂ t) = productBaseChangeProj k' f₁ f₂ :=
    pullback.hom_ext
      ((congrArg (toScheme B _ hS).map (siteCubeMap_fst F₁ F₂ t)).trans
        (productBaseChangeProj_fst k' f₁ f₂).symm)
      ((congrArg (toScheme B _ hS).map (siteCubeMap_snd F₁ F₂ t)).trans
        (productBaseChangeProj_snd k' f₁ f₂).symm)
  exact ht ▸ isPartnerKernel_siteCubeMap F₁ F₂ t hE

end DCAG.FieldKernels
