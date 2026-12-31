/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentPushforwardLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeAdjointKernel

/-!
# Coherence of the convolution of kernels on schemes

Let $f_i \colon Y_i \to S$ be proper morphisms of schemes with $S$ Noetherian.

## Main results

* `DCAG.IntegralTransform.isPseudoCoherent_fourierMukaiConvolution`: the convolution of
  pseudo-coherent kernels is pseudo-coherent.
* `DCAG.IntegralTransform.boundedCoherentDerived_of_isEquivalenceOn`: a pseudo-coherent
  kernel whose integral transform is an equivalence is bounded.
* `DCAG.IntegralTransform.isEquivalenceOn_derivedQuasiCoherent_fourierMukai`: an integral
  transform which is an equivalence on the bounded complexes with coherent cohomology is one on the
  complexes with quasi-coherent cohomology.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*.
* [Stacks Project, Tag 0FYS](https://stacks.math.columbia.edu/tag/0FYS)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver
open DCAG.CategoricalPreliminaries DCAG.Equivalence DCAG.Openness

open DCAG.AlgebraicGeometry.ProperSupportCoherent
  (isPseudoCoherent_derivedPushforwardModules_of_isProper)

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- **The convolution of pseudo-coherent kernels is pseudo-coherent** ([GL26, Remark 2.27], for
schemes): pullbacks and derived tensor products of pseudo-coherent complexes are pseudo-coherent,
and so are their direct images along proper morphisms to Noetherian schemes. -/
theorem isPseudoCoherent_fourierMukaiConvolution {S Y₁ Y₂ Y₃ : Scheme.{u}} (f₁ : Y₁ ⟶ S)
    (f₂ : Y₂ ⟶ S) (f₃ : Y₃ ⟶ S) [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
    [AlgebraicGeometry.IsProper f₃] [AlgebraicGeometry.IsNoetherian (pullback f₁ f₃)]
    {K : DerivedCategory (pullback f₁ f₂).Modules} {K' : DerivedCategory (pullback f₂ f₃).Modules}
    (hK : RingedSpace.IsPseudoCoherent (X := (pullback f₁ f₂).toRingedSpace) K)
    (hK' : RingedSpace.IsPseudoCoherent (X := (pullback f₂ f₃).toRingedSpace) K') :
    RingedSpace.IsPseudoCoherent (X := (pullback f₁ f₃).toRingedSpace)
      (fourierMukaiConvolution f₁ f₂ f₃ K K') := by
  have : AlgebraicGeometry.IsProper (fourierMukaiPr13 f₁ f₂ f₃) := by
    have : AlgebraicGeometry.IsProper
        (fourierMukaiPr13 f₁ f₂ f₃ ≫ pullback.fst f₁ f₃ ≫ f₁) := by
      rw [← Category.assoc, fourierMukaiPr13_fst]
      have : AlgebraicGeometry.IsProper (fourierMukaiPr12 f₁ f₂ f₃) :=
        inferInstanceAs (AlgebraicGeometry.IsProper (pullback.fst _ f₃))
      infer_instance
    exact IsProper.of_comp _ (pullback.fst f₁ f₃ ≫ f₁)
  exact isPseudoCoherent_derivedPushforwardModules_of_isProper
    (fourierMukaiPr13 f₁ f₂ f₃) _
    (RingedSpace.isPseudoCoherent_derivedTensorProduct
      (fourierMukaiTripleProduct f₁ f₂ f₃).toRingedSpace
      (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct _) _ _
      (DerivedFibreBetti.isPseudoCoherent_derivedPullback _ _ hK)
      (DerivedFibreBetti.isPseudoCoherent_derivedPullback _ _ hK'))

section Site

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The complex on the represented space which corresponds to a pseudo-coherent complex on a
Noetherian scheme is bounded above with coherent cohomology. -/
theorem dminusCoh_schemeAssociated_obj (T : BigFppfOver B S hS)
    [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj T)]
    {E : DerivedCategory ((toScheme B S hS).obj T).Modules}
    (hE : RingedSpace.IsPseudoCoherent (X := ((toScheme B S hS).obj T).toRingedSpace) E) :
    DminusCoh (schemeSpace T) ((schemeAssociated T).obj E) := by
  have hq := isQuasicoherentDerived_of_isPseudoCoherent _ E hE
  obtain ⟨⟨b, hb⟩, hc⟩ := (isPseudoCoherent_iff_boundedAbove_coherent_homology _ ⟨E, hq⟩).1 hE
  refine ⟨⟨b, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
  · have : ((DerivedCategory.homologyFunctor ((toScheme B S hS).obj T).Modules n).obj
      E).IsQuasicoherent := hq n
    exact ((schemeAssociatedHomologyIso T n).app E).isZero_iff.2
      ((isZero_representedAssociatedModule_iff B S hS T _).2 (hb n hn))
  · exact (DCAG.Duality.coh_iff_isCoherent _ _).2 <|
      ((isCoherent.{u, u} B S hS (schemeSpace T).1
      (schemeSpace T).2).prop_iff_of_iso ((schemeAssociatedHomologyIso T n).app E)).2
        ((isCoherent_representedQuasicoherentSchemeEquivalence_iff B S hS T ⟨_, hq n⟩).2 (hc n))

variable {T₁ T₂ P : BigFppfOver B S hS} (f : T₁ ⟶ P) (g : T₂ ⟶ P)
  [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj P)]
  [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj T₁)]
  [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj T₂)]
  [hN : AlgebraicGeometry.IsNoetherian
    (pullback ((toScheme B S hS).map f) ((toScheme B S hS).map g))]
  [h₁ : AlgebraicGeometry.IsProper ((toScheme B S hS).map f)]
  [h₂ : AlgebraicGeometry.IsProper ((toScheme B S hS).map g)]
  (E : DerivedCategory (pullback ((toScheme B S hS).map f) ((toScheme B S hS).map g)).Modules)

include hN h₁ h₂ in
/-- `boundedCoherentDerived_of_isEquivalenceOn` for schemes of a big fppf site. -/
theorem boundedCoherentDerived_of_isEquivalenceOn_site
    (hE : RingedSpace.IsPseudoCoherent
      (X := (pullback ((toScheme B S hS).map f) ((toScheme B S hS).map g)).toRingedSpace) E)
    (h : IsEquivalenceOn (DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T₁))
      (DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T₂))
      (fourierMukai ((toScheme B S hS).map f) ((toScheme B S hS).map g) E)) :
    boundedCoherentDerived _ E := by
  have : AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj (BigFppfOver.fibreProduct f g)) := hN
  have hEq := isQuasicoherentDerived_of_isPseudoCoherent _ E hE
  have hP := isNoetherian_yoneda_of_isNoetherian P
  have hY₁ := isNoetherian_yoneda_of_isNoetherian T₁
  have hf : IsProperHom (schemeSpaceMap f) := (Space.isProper_yoneda_map_iff B S hS f).2 h₁
  have hW := BaseChange.isNoetherianSpace_of_isProperHom
    (pullback.fst (schemeSpaceMap f) (schemeSpaceMap g)) hY₁
    (BaseChange.isProperHom_fst ((Space.isProper_yoneda_map_iff B S hS g).2 h₂))
  have hD := dminusCoh_schemeAssociated_obj (BigFppfOver.fibreProduct f g) hE
  have hK : DminusCoh _ (schemeKernel f g E) := BaseChange.dminusCoh_of_isPseudoCoherent hW
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ _
      (BaseChange.dqc_of_dminusCoh hD))
    (isPseudoCoherent_smallEtaleDerivedModulePullback _ _
      (BaseChange.isPseudoCoherent_of_dminusCoh (isNoetherian_yoneda_of_isNoetherian _) hD))
  exact (dbCoh_schemeKernel_iff f g E hEq).1
    (Invariance.dbCoh_of_isEquivalenceOn_transformOver _ _ hP hY₁
      (isNoetherian_yoneda_of_isNoetherian T₂) hf hK
      ((isEquivalenceOn_dqc_transformOver_schemeKernel_iff f g E hEq).2 h))

include hN h₁ h₂ in
/-- `isEquivalenceOn_derivedQuasiCoherent_fourierMukai` for schemes of a big fppf site. -/
theorem isEquivalenceOn_derivedQuasiCoherent_fourierMukai_site (hE : boundedCoherentDerived _ E)
    (h : IsEquivalenceOn (boundedCoherentDerived ((toScheme B S hS).obj T₁))
      (boundedCoherentDerived ((toScheme B S hS).obj T₂))
      (fourierMukai ((toScheme B S hS).map f) ((toScheme B S hS).map g) E)) :
    IsEquivalenceOn (DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T₁))
      (DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T₂))
      (fourierMukai ((toScheme B S hS).map f) ((toScheme B S hS).map g) E) := by
  have hEq := boundedCoherentDerived_le_isQuasicoherent _ E hE
  have hP := isNoetherian_yoneda_of_isNoetherian P
  have hf : IsProperHom (schemeSpaceMap f) := (Space.isProper_yoneda_map_iff B S hS f).2 h₁
  have hg : IsProperHom (schemeSpaceMap g) := (Space.isProper_yoneda_map_iff B S hS g).2 h₂
  have hK := (dbCoh_schemeKernel_iff f g E hEq).2 hE
  have hΦ := (isEquivalenceOn_transformOver_schemeKernel_iff f g E hEq).2 h
  obtain ⟨h₁', h₂'⟩ := Invariance.isRelPerfOver_of_isEquivalenceOn_dbCoh hP hf hg hK hΦ
  have htfae := Equivalence.tfae_fFOrEquivOn_dqc_dbCoh_perf _ _ hP
    (isNoetherian_yoneda_of_isNoetherian T₁) (isNoetherian_yoneda_of_isNoetherian T₂) hf hg _ hK
    h₁' h₂' true
  simp only [fFOrEquivOn_true] at htfae
  exact (isEquivalenceOn_dqc_transformOver_schemeKernel_iff f g E hEq).1 ((htfae.out 1 2).2 hΦ)

end Site

variable {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S) [AlgebraicGeometry.IsNoetherian S]
  [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian Y₂]
  [AlgebraicGeometry.IsNoetherian (pullback f₁ f₂)] [AlgebraicGeometry.IsProper f₁]
  [AlgebraicGeometry.IsProper f₂] (E : DerivedCategory (pullback f₁ f₂).Modules)

/-- **A pseudo-coherent kernel whose integral transform is an equivalence is bounded** with coherent
cohomology ([GL26, Remark 6.3], for the represented algebraic spaces). -/
theorem boundedCoherentDerived_of_isEquivalenceOn
    (hE : RingedSpace.IsPseudoCoherent (X := (pullback f₁ f₂).toRingedSpace) E)
    (h : IsEquivalenceOn (DCAG.Duality.derivedQuasiCoherent Y₁)
      (DCAG.Duality.derivedQuasiCoherent Y₂) (fourierMukai f₁ f₂ E)) :
    boundedCoherentDerived _ E := by
  have key := induction_on_site.{u} (motive := fun {S Y₁ Y₂} f₁ f₂ ↦
    ∀ [AlgebraicGeometry.IsNoetherian S]
    [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian Y₂]
    [AlgebraicGeometry.IsNoetherian (pullback f₁ f₂)] [AlgebraicGeometry.IsProper f₁]
    [AlgebraicGeometry.IsProper f₂] (E : DerivedCategory (pullback f₁ f₂).Modules)
    (_ : RingedSpace.IsPseudoCoherent (X := (pullback f₁ f₂).toRingedSpace) E)
    (_ : IsEquivalenceOn (DCAG.Duality.derivedQuasiCoherent Y₁)
      (DCAG.Duality.derivedQuasiCoherent Y₂) (fourierMukai f₁ f₂ E)),
    boundedCoherentDerived _ E) ?_ f₁ f₂
  · exact key E hE h
  · exact fun f g _ _ _ _ _ _ E hE h ↦ boundedCoherentDerived_of_isEquivalenceOn_site f g E hE h

/-- **An integral transform which is an equivalence on the bounded complexes with coherent
cohomology is one on the complexes with quasi-coherent cohomology** ([GL26, Remark 2.6], for the
represented algebraic spaces). -/
theorem isEquivalenceOn_derivedQuasiCoherent_fourierMukai (hE : boundedCoherentDerived _ E)
    (h : IsEquivalenceOn (boundedCoherentDerived Y₁) (boundedCoherentDerived Y₂)
      (fourierMukai f₁ f₂ E)) :
    IsEquivalenceOn (DCAG.Duality.derivedQuasiCoherent Y₁)
      (DCAG.Duality.derivedQuasiCoherent Y₂) (fourierMukai f₁ f₂ E) := by
  have key := induction_on_site.{u} (motive := fun {S Y₁ Y₂} f₁ f₂ ↦
    ∀ [AlgebraicGeometry.IsNoetherian S]
    [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian Y₂]
    [AlgebraicGeometry.IsNoetherian (pullback f₁ f₂)] [AlgebraicGeometry.IsProper f₁]
    [AlgebraicGeometry.IsProper f₂] (E : DerivedCategory (pullback f₁ f₂).Modules)
    (_ : boundedCoherentDerived _ E)
    (_ : IsEquivalenceOn (boundedCoherentDerived Y₁) (boundedCoherentDerived Y₂)
      (fourierMukai f₁ f₂ E)), IsEquivalenceOn (DCAG.Duality.derivedQuasiCoherent Y₁)
      (DCAG.Duality.derivedQuasiCoherent Y₂) (fourierMukai f₁ f₂ E)) ?_ f₁ f₂
  · exact key E hE h
  · exact fun f g _ _ _ _ _ _ E hE h ↦
      isEquivalenceOn_derivedQuasiCoherent_fourierMukai_site f g E hE h

end DCAG.IntegralTransform
