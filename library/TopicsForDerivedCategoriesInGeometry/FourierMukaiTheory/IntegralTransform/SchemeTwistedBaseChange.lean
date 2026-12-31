/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.ParasiticLisseEtaleVanishing
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeAdjointKernel

/-!
# Flat base change for the twisted structure sheaf of a proper morphism of schemes

Let $f_1 \colon Y_1 \to S$ and $f_2 \colon Y_2 \to S$ be morphisms of Noetherian schemes with
projections $p_1$ and $p_2$ of $Y_1 \times_S Y_2$.  If $f_1$ is proper and $f_2$ is flat, then
$p_2^\times\mathcal{O}_{Y_2} \cong \mathbf{L}p_1^*f_1^\times\mathcal{O}_S$, where $g^\times$ is the
right adjoint of $\mathbf{R}g_*$ on the complexes with quasi-coherent cohomology.

## Main results

* `DCAG.IntegralTransform.nonempty_twistedStructureSheaf_snd_iso`,
  `DCAG.IntegralTransform.nonempty_twistedStructureSheaf_fst_iso`: the two isomorphisms.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 0E9U.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace DCAG.Duality DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

section Site

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The twisted structure sheaves on the Zariski and on the étale site correspond**: the complex
on $h_W$ corresponding to $q^\times\mathcal{O}_T$ is $h_q^\times\mathcal{O}_{h_T}$. -/
theorem nonempty_associatedQc_twistedStructureSheaf_iso {W T : BigFppfOver B S hS} (q : W ⟶ T)
    [CompactSpace ((toScheme B S hS).obj W)] [QuasiSeparatedSpace ((toScheme B S hS).obj W)]
    [CompactSpace ((toScheme B S hS).obj T)] [QuasiSeparatedSpace ((toScheme B S hS).obj T)]
    (hq : IsQcqsHom (schemeSpaceMap q)) :
    Nonempty ((associatedQc W).functor.obj ((toScheme B S hS).map q).twistedStructureSheaf ≅
      (upperTimes (schemeSpaceMap q) hq).obj (structureQcObj (schemeSpace T))) := by
  obtain ⟨i⟩ := (((toScheme B S hS).map q).twistedInverseImageQcAdj.representableBy
    ((toScheme B S hS).obj T).structureSheafQc).nonempty_iso_rightAdjoint_obj
      (upperTimesAdj (schemeSpaceMap q) hq) (associatedQc W).functor
      (associatedQc T).fullyFaithfulFunctor (pushforwardQcAssociatedIso q hq)
  exact ⟨i ≪≫ (upperTimes _ hq).mapIso (associatedQcStructureSheafIso T)⟩

/-- Flat base change for the twisted structure sheaf, for a square of a big fppf site which is
cartesian on the represented spaces. -/
theorem nonempty_twistedStructureSheaf_iso_site {W T₁ T₂ P : BigFppfOver B S hS} {p : W ⟶ T₁}
    {q : W ⟶ T₂} {f : T₁ ⟶ P} {g : T₂ ⟶ P}
    (sq : IsPullback (schemeSpaceMap p) (schemeSpaceMap q) (schemeSpaceMap f) (schemeSpaceMap g))
    [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj P)]
    [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj T₁)]
    [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj T₂)]
    [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj W)]
    [hf : AlgebraicGeometry.IsProper ((toScheme B S hS).map f)]
    [hg : Flat ((toScheme B S hS).map g)] :
    Nonempty (((toScheme B S hS).map q).twistedStructureSheaf.obj ≅
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        ((toScheme B S hS).map p).toLRSHom.toShHom).obj
          ((toScheme B S hS).map f).twistedStructureSheaf.obj) := by
  have hN (U : BigFppfOver B S hS) [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj U)] :
      IsNoetherianSpace (schemeSpace U) := isNoetherian_yoneda_of_isNoetherian U
  have hf₀ := isQcqsHom_of_qcqs (schemeSpaceMap f) (hN T₁).1 (hN T₁).2.1 (hN P).2.1
  have hq₀ := isQcqsHom_of_qcqs (schemeSpaceMap q) (hN W).1 (hN W).2.1 (hN T₂).2.1
  obtain ⟨i⟩ := nonempty_associatedQc_twistedStructureSheaf_iso f hf₀
  obtain ⟨j⟩ := nonempty_associatedQc_twistedStructureSheaf_iso q hq₀
  have := isIso_upperTimesBaseChange_app_of_isFlat sq hf₀
    ((Space.isProper_yoneda_map_iff B S hS f).2 hf) (hN T₁) (hN P) (hN T₂)
    ((Stack.isFlat_yoneda_map_iff B S hS g).2 hg)
    (structureQcObj (schemeSpace P)) (dplusQc_structureQcObj _)
  let bc := asIso ((upperTimesBaseChange sq hf₀ (hN T₂).1 (hN T₂).2.1
    ((Stack.isFlat_yoneda_map_iff B S hS g).2 hg)).app (structureQcObj (schemeSpace P)))
  let c : (associatedQc W).functor.obj ⟨_, isQCohAll_dpull ((toScheme B S hS).map p)
      ((toScheme B S hS).map f).twistedStructureSheaf.property⟩ ≅
      (pullQc (schemeSpaceMap p)).obj
        ((associatedQc T₁).functor.obj ((toScheme B S hS).map f).twistedStructureSheaf) :=
    ObjectProperty.isoMk _ ((representedQuasicoherentEquivalenceFunctorCompιIso W).app _ ≪≫
      (representedDerivedPullbackComparisonIso p).symm.app _ ≪≫ (pull (schemeSpaceMap p)).mapIso
        ((representedQuasicoherentEquivalenceFunctorCompιIso T₁).app
          ((toScheme B S hS).map f).twistedStructureSheaf).symm)
  exact ⟨(ObjectProperty.ι _).mapIso ((associatedQc W).fullyFaithfulFunctor.preimageIso
    (c ≪≫ (pullQc (schemeSpaceMap p)).mapIso i ≪≫ bc ≪≫
      (upperTimes (schemeSpaceMap q) hq₀).mapIso (pullStructureQcIso (schemeSpaceMap g)) ≪≫
      j.symm)).symm⟩

end Site

variable {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S) [AlgebraicGeometry.IsNoetherian S]
  [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian Y₂]
  [AlgebraicGeometry.IsNoetherian (pullback f₁ f₂)]

/-- **Flat base change for the twisted structure sheaf**: for $f_1$ proper and $f_2$ flat,
$p_2^\times\mathcal{O}_{Y_2} \cong \mathbf{L}p_1^*f_1^\times\mathcal{O}_S$ ([Stacks, Tag 0E9U];
[GL26, Lemma 9.1], for the represented algebraic spaces). -/
theorem nonempty_twistedStructureSheaf_snd_iso [AlgebraicGeometry.IsProper f₁] [Flat f₂] :
    Nonempty ((pullback.snd f₁ f₂).twistedStructureSheaf.obj ≅
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        (pullback.fst f₁ f₂).toLRSHom.toShHom).obj f₁.twistedStructureSheaf.obj) := by
  have key := induction_on_site.{u} (motive := fun {S Y₁ Y₂} f₁ f₂ ↦
    ∀ [AlgebraicGeometry.IsNoetherian S]
    [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian Y₂]
    [AlgebraicGeometry.IsNoetherian (pullback f₁ f₂)] [AlgebraicGeometry.IsProper f₁] [Flat f₂],
    Nonempty ((pullback.snd f₁ f₂).twistedStructureSheaf.obj ≅
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        (pullback.fst f₁ f₂).toLRSHom.toShHom).obj f₁.twistedStructureSheaf.obj)) ?_ f₁ f₂
  · exact key
  intro B S hS T₁ T₂ P f g _ _ _ hN _ _
  have : AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj (BigFppfOver.fibreProduct f g)) := hN
  exact nonempty_twistedStructureSheaf_iso_site (isPullback_schemeSpaceMap_fibreProduct f g)

/-- **Flat base change for the twisted structure sheaf**: for $f_2$ proper and $f_1$ flat,
$p_1^\times\mathcal{O}_{Y_1} \cong \mathbf{L}p_2^*f_2^\times\mathcal{O}_S$ ([Stacks, Tag 0E9U];
[GL26, Lemma 9.1], for the represented algebraic spaces). -/
theorem nonempty_twistedStructureSheaf_fst_iso [AlgebraicGeometry.IsProper f₂] [Flat f₁] :
    Nonempty ((pullback.fst f₁ f₂).twistedStructureSheaf.obj ≅
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        (pullback.snd f₁ f₂).toLRSHom.toShHom).obj f₂.twistedStructureSheaf.obj) := by
  have key := induction_on_site.{u} (motive := fun {S Y₁ Y₂} f₁ f₂ ↦
    ∀ [AlgebraicGeometry.IsNoetherian S]
    [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian Y₂]
    [AlgebraicGeometry.IsNoetherian (pullback f₁ f₂)] [AlgebraicGeometry.IsProper f₂] [Flat f₁],
    Nonempty ((pullback.fst f₁ f₂).twistedStructureSheaf.obj ≅
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        (pullback.snd f₁ f₂).toLRSHom.toShHom).obj f₂.twistedStructureSheaf.obj)) ?_ f₁ f₂
  · exact key
  intro B S hS T₁ T₂ P f g _ _ _ hN _ _
  have : AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj (BigFppfOver.fibreProduct f g)) := hN
  exact nonempty_twistedStructureSheaf_iso_site (isPullback_schemeSpaceMap_fibreProduct f g).flip

end DCAG.IntegralTransform
