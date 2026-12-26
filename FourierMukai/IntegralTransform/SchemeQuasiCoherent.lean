/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Noetherian
import FourierMukai.IntegralTransform.SchemeFourierMukai
import FourierMukai.Invariance.Gorenstein
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet

/-!
# Fourier–Mukai equivalences of proper schemes on bounded coherent complexes

Let `Y₁` and `Y₂` be schemes proper over a Noetherian scheme `S`, and let
`E ∈ D^b_coh(Y₁ ×_S Y₂)`. If the Fourier–Mukai functor `Φ_E` is an equivalence
`D_qc(Y₁) ⥤ D_qc(Y₂)`, then it restricts to an equivalence `D^b_coh(Y₁) ⥤ D^b_coh(Y₂)`. This is
[GL26, Remark 2.7 and Lemma 10.9] for the algebraic spaces represented by the two schemes.

## Main results

* `FourierMukai.IntegralTransform.isEquivalenceOn_dqc_transformOver_schemeKernel_iff`: the
  comparison of the integral transforms of schemes and of the represented spaces, on `D_qc`.
* `FourierMukai.IntegralTransform.isEquivalenceOn_boundedCoherentDerived_fourierMukai`: the
  statement above.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver
open FourierMukai.CategoricalPreliminaries FourierMukai.Equivalence FourierMukai.Openness

namespace FourierMukai.IntegralTransform

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

section Site

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {T₁ T₂ P : BigFppfOver B S hS}

/-- The functor `ε^* : D(T) ⥤ D(h_T)` restricts to an equivalence `D_qc(T) ⥤ D_qc(h_T)`. -/
theorem isEquivalenceOn_dqc_schemeAssociated (T : BigFppfOver B S hS) :
    IsEquivalenceOn (Stacks.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T))
      (Dqc (schemeSpace T)) (schemeAssociated T) :=
  have : (Dqc (schemeSpace T)).IsClosedUnderIsomorphisms :=
    AlgebraicSpace.isClosedUnderIsomorphisms_dqc (schemeSpace T)
  let e : (Stacks.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T)).FullSubcategory ≌
      (Dqc (schemeSpace T)).FullSubcategory := representedQuasicoherentDerivedEquivalence B S hS T
  isEquivalenceOn_of_iso e.functor (representedQuasicoherentEquivalenceFunctorCompιIso T)

variable (f : T₁ ⟶ P) (g : T₂ ⟶ P)

/-- **The Fourier–Mukai functor of schemes with kernel `K` is an equivalence on `D_qc` if and only
if the integral transform of the represented spaces is**, for schemes `T₁`, `T₂` over `P`, with
`T₁ ⟶ P` quasi-compact and quasi-separated, and `K ∈ D_qc(T₁ ×_P T₂)`. -/
theorem isEquivalenceOn_dqc_transformOver_schemeKernel_iff
    [QuasiCompact ((toScheme B S hS).map f)] [QuasiSeparated ((toScheme B S hS).map f)]
    (K : DerivedCategory (pullback ((toScheme B S hS).map f) ((toScheme B S hS).map g)).Modules)
    (hK : Stacks.Duality.derivedQuasiCoherent _ K) :
    IsEquivalenceOn (Dqc (schemeSpace T₁)) (Dqc (schemeSpace T₂))
        (transformOver (schemeSpaceMap f) (schemeSpaceMap g) (schemeKernel f g K)) ↔
      IsEquivalenceOn (Stacks.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T₁))
        (Stacks.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T₂))
        (fourierMukai ((toScheme B S hS).map f) ((toScheme B S hS).map g) K) := by
  have : QuasiCompact ((toScheme B S hS).map (BigFppfOver.fibreProductSnd f g)) :=
    inferInstanceAs (QuasiCompact (pullback.snd ((toScheme B S hS).map f) _))
  have : QuasiSeparated ((toScheme B S hS).map (BigFppfOver.fibreProductSnd f g)) :=
    inferInstanceAs (QuasiSeparated (pullback.snd ((toScheme B S hS).map f) _))
  have (X : AlgebraicSpaces B S hS) : (Dqc X).IsClosedUnderIsomorphisms :=
    AlgebraicSpace.isClosedUnderIsomorphisms_dqc X
  let e := schemeSpaceFibreProductIso f g
  refine (fFOrEquivOn_spanTransform_iff true (fun X ↦ Dqc X) (fun _ ↦ inferInstance)
    (fun i _ hE ↦ (dqc_pull_iso_iff i _).2 hE) _ _ _
    (schemeSpaceMap (BigFppfOver.fibreProductFst f g))
    (schemeSpaceMap (BigFppfOver.fibreProductSnd f g))
    ((schemeAssociated (BigFppfOver.fibreProduct f g)).obj K)
    (Iso.refl _) (Iso.refl _) e ?_ ?_ (pullPullInvIso e _).symm).symm.trans
    (isEquivalenceOn_iff_of_square (isEquivalenceOn_dqc_schemeAssociated T₁)
      (isEquivalenceOn_dqc_schemeAssociated T₂)
      (representedDerivedAssociatedModuleSpanIso (BigFppfOver.fibreProductFst f g)
        (BigFppfOver.fibreProductSnd f g) K hK)
      fun M hM _ ↦ isQuasicoherent_homology_fourierMukai _ _ K hK M hM).symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact (IsPullback.isoPullback_hom_fst _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact (IsPullback.isoPullback_hom_snd _).symm

end Site

/-- **Fourier–Mukai equivalences on `D_qc` restrict to `D^b_coh`.** For schemes `Y₁` and `Y₂` proper
over a Noetherian scheme `S` and `E ∈ D^b_coh(Y₁ ×_S Y₂)` such that `Φ_E` is an equivalence
`D_qc(Y₁) ⥤ D_qc(Y₂)`, the functor `Φ_E` restricts to an equivalence `D^b_coh(Y₁) ⥤ D^b_coh(Y₂)`
([GL26, Remark 2.7 and Lemma 10.9], for the represented algebraic spaces). -/
theorem isEquivalenceOn_boundedCoherentDerived_fourierMukai {S Y₁ Y₂ : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian S] (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S) [AlgebraicGeometry.IsProper f₁]
    [AlgebraicGeometry.IsProper f₂] (E : DerivedCategory (pullback f₁ f₂).Modules)
    (hE : boundedCoherentDerived _ E)
    (h : IsEquivalenceOn (Stacks.Duality.derivedQuasiCoherent Y₁)
      (Stacks.Duality.derivedQuasiCoherent Y₂) (fourierMukai f₁ f₂ E)) :
    IsEquivalenceOn (boundedCoherentDerived Y₁) (boundedCoherentDerived Y₂)
      (fourierMukai f₁ f₂ E) := by
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing.{u} {S, Y₁, Y₂, ⊤_ Scheme.{u}}
  have hS : B.Contains S := hB _ (by simp)
  have hY₁ : B.Contains Y₁ := hB _ (by simp)
  have hY₂ : B.Contains Y₂ := hB _ (by simp)
  have hZ : B.Contains (⊤_ Scheme.{u}) := hB _ (by simp)
  let P := siteObject B S hS hS (𝟙 S)
  let F₁ : siteObject B S hS hY₁ f₁ ⟶ P :=
    Over.homMk (ObjectProperty.homMk f₁) (ObjectProperty.hom_ext _ (Category.comp_id f₁))
  let F₂ : siteObject B S hS hY₂ f₂ ⟶ P :=
    Over.homMk (ObjectProperty.homMk f₂) (ObjectProperty.hom_ext _ (Category.comp_id f₂))
  have hP : AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj P) :=
    ‹AlgebraicGeometry.IsNoetherian S›
  have h₁ : AlgebraicGeometry.IsProper ((toScheme B S hS).map F₁) :=
    ‹AlgebraicGeometry.IsProper f₁›
  have h₂ : AlgebraicGeometry.IsProper ((toScheme B S hS).map F₂) :=
    ‹AlgebraicGeometry.IsProper f₂›
  have hN₁ : AlgebraicGeometry.IsNoetherian Y₁ :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian f₁
      __ := QuasiCompact.compactSpace_of_compactSpace f₁ }
  have hN₂ : AlgebraicGeometry.IsNoetherian Y₂ :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian f₂
      __ := QuasiCompact.compactSpace_of_compactSpace f₂ }
  have hN : AlgebraicGeometry.IsNoetherian (pullback f₁ f₂) :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f₁ f₂)
      __ := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f₁ f₂) }
  have : AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj (siteObject B S hS hY₁ f₁)) := hN₁
  have : AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj (siteObject B S hS hY₂ f₂)) := hN₂
  have : AlgebraicGeometry.IsNoetherian
      (pullback ((toScheme B S hS).map F₁) ((toScheme B S hS).map F₂)) := hN
  have hE' := boundedCoherentDerived_le_isQuasicoherent _ E hE
  exact (isEquivalenceOn_transformOver_schemeKernel_iff F₁ F₂ E hE').1
    (Invariance.isEquivalenceOn_dbCoh_of_dqc (hZ := hZ) (isNoetherian_yoneda_of_isNoetherian P)
      ((Space.isProper_yoneda_map_iff B S hS F₁).2 h₁)
      ((Space.isProper_yoneda_map_iff B S hS F₂).2 h₂)
      ((dbCoh_schemeKernel_iff F₁ F₂ E hE').2 hE)
      ((isEquivalenceOn_dqc_transformOver_schemeKernel_iff F₁ F₂ E hE').2 h))

end FourierMukai.IntegralTransform
