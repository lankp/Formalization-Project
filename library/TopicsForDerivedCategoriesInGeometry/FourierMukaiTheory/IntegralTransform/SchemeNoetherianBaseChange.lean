/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedFibreBettiBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackFlat
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.FibreProductBaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeAdjointKernel

/-!
# Noetherian base change of relative perfectness for schemes

A relatively perfect complex on a fibre product stays relatively perfect after a base change of
Noetherian schemes, and tensoring with it preserves bounded complexes with coherent cohomology.

## Main results

* `DCAG.IntegralTransform.isRelativelyPerfectOver_derivedPullback_of_isPullback`: relative
  perfectness of a complex on $Y_1 \times_X Y_2$ over $Y_1$ is stable under a base change $T \to X$
  of Noetherian schemes, for $Y_1$ and $Y_2$ proper over $X$ and $Y_2$ flat over $X$.
* `DCAG.IntegralTransform.boundedCoherentDerived_derivedPullback_of_flat`: the derived
  pullback along a flat morphism preserves the bounded complexes with coherent cohomology.
* `DCAG.IntegralTransform.boundedCoherentDerived_tensor_derivedPullback`: so does the
  derived tensor product with a relatively perfect complex.

## References

* [GL26, Corollary 6.18]

## Tags

relatively perfect complex, base change, coherent sheaf
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver AlgebraicGeometry.Scheme.Modules
open DCAG.DerivedTensor.RingedSite (derivedTensorProductFunctor)
open DCAG.AlgebraicGeometry.ProperSupportCoherent
  (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent)

universe u

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace DCAG.RelativelyPerfect DCAG.BaseChange

section Site

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Relative perfectness of a complex on a scheme and of the corresponding complex on the
represented space. -/
theorem isRelativelyPerfect_schemeAssociated_iff {W T : BigFppfOver B S hS}
    [QuasiSeparatedSpace ((toScheme B S hS).obj T)] (q : W ⟶ T)
    {E : DerivedCategory ((toScheme B S hS).obj W).Modules}
    (hE : DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj W) E) :
    IsRelativelyPerfect (schemeSpaceMap q) ((schemeAssociated W).obj E) ↔
      IsRelativelyPerfectOver ((toScheme B S hS).map q) E := by
  let i := ((pullPseudofunctor B S hS).pullId (schemeSpace W)).app ((schemeAssociated W).obj E)
  exact Iff.trans ⟨fun h ↦ isRelativelyPerfect_of_iso i.symm h,
    fun h ↦ isRelativelyPerfect_of_iso i h⟩
    (isRelativelyPerfect_pull_schemeAssociated_iff q (Iso.refl _) (Category.id_comp _) hE)

/-- Noetherian base change of relative perfectness for schemes of a big fppf site. -/
theorem isRelativelyPerfectOver_derivedPullback_of_isPullback_site
    {X T Y₁ Y₂ Z U W : BigFppfOver B S hS} {f₁ : Y₁ ⟶ X} {f₂ : Y₂ ⟶ X} {t : T ⟶ X}
    {z₁ : Z ⟶ Y₁} {z₂ : Z ⟶ Y₂} {u₁ : U ⟶ Y₁} {u₂ : U ⟶ T} {q : W ⟶ Z} {s : W ⟶ U}
    (hZ : IsPullback z₁ z₂ f₁ f₂) (hU : IsPullback u₁ u₂ f₁ t) (hW : IsPullback q s z₁ u₁)
    [hX : AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj X)]
    [hT : AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj T)]
    [hf₁ : AlgebraicGeometry.IsProper ((toScheme B S hS).map f₁)]
    [hf₂ : AlgebraicGeometry.IsProper ((toScheme B S hS).map f₂)]
    [hfl : Flat ((toScheme B S hS).map f₂)]
    [QuasiSeparatedSpace ((toScheme B S hS).obj Y₁)]
    [QuasiSeparatedSpace ((toScheme B S hS).obj U)]
    {E : DerivedCategory ((toScheme B S hS).obj Z).Modules}
    (hE : IsRelativelyPerfectOver ((toScheme B S hS).map z₁) E) :
    IsRelativelyPerfectOver ((toScheme B S hS).map s)
      ((derivedPullbackModules ((toScheme B S hS).map q)).obj E) := by
  have hfl' : IsFlatHom (schemeSpaceMap f₂) :=
    (holdsOnEveryEtaleChart_yoneda_map_iff (B := B) (S := S) (hS := hS)
      isEtaleLocalOnSourceAndTarget_flat f₂).2 hfl
  refine (isRelativelyPerfect_schemeAssociated_iff s (isQCohAll_dpull _ hE.1)).1 ?_
  exact isRelativelyPerfect_of_iso ((representedDerivedPullbackComparisonIso q).app E)
    (isRelativelyPerfect_pull_of_isPullback_of_isNoetherianSpace
      (isPullback_schemeSpaceMap_iff.2 hZ) (isPullback_schemeSpaceMap_iff.2 hU)
      (isPullback_schemeSpaceMap_iff.2 hW) (isNoetherian_yoneda_of_isNoetherian X)
      (isNoetherian_yoneda_of_isNoetherian T) ((Space.isProper_yoneda_map_iff B S hS f₁).2 hf₁)
      ((Space.isProper_yoneda_map_iff B S hS f₂).2 hf₂) hfl'
      ((isRelativelyPerfect_schemeAssociated_iff z₁ hE.1).2 hE))

end Site

attribute [local instance 100000] HasDerivedCategory.standard

/-- **Noetherian base change of relative perfectness for schemes.** Let $X$ and $T$ be Noetherian,
$Y_1$ and $Y_2$ proper over $X$, $Y_2$ flat over $X$, $T \to X$ a morphism, $Z = Y_1 \times_X Y_2$,
$U = Y_1 \times_X T$ and $W = Z \times_{Y_1} U$ with projection $q \colon W \to Z$. If $E$ on $Z$ is
relatively perfect over $Y_1$, then $\mathbf{L}q^*E$ is relatively perfect over $U$
([GL26, Corollary 6.18]). -/
theorem isRelativelyPerfectOver_derivedPullback_of_isPullback {X T Y₁ Y₂ Z U W : Scheme.{u}}
    {f₁ : Y₁ ⟶ X} {f₂ : Y₂ ⟶ X} {t : T ⟶ X} {z₁ : Z ⟶ Y₁} {z₂ : Z ⟶ Y₂} {u₁ : U ⟶ Y₁}
    {u₂ : U ⟶ T} {q : W ⟶ Z} {s : W ⟶ U} (hZ : IsPullback z₁ z₂ f₁ f₂) (hU : IsPullback u₁ u₂ f₁ t)
    (hW : IsPullback q s z₁ u₁) [hX : AlgebraicGeometry.IsNoetherian X]
    [hT : AlgebraicGeometry.IsNoetherian T] [hf₁ : AlgebraicGeometry.IsProper f₁]
    [hf₂ : AlgebraicGeometry.IsProper f₂] [hfl : Flat f₂]
    [hY₁ : QuasiSeparatedSpace Y₁] [hU' : QuasiSeparatedSpace U]
    {E : DerivedCategory Z.Modules} (hE : IsRelativelyPerfectOver z₁ E) :
    IsRelativelyPerfectOver s ((derivedPullbackModules q).obj E) := by
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing.{u} {X, T, Y₁, Y₂, Z, U, W}
  have hX' : B.Contains X := hB _ (by simp)
  let O {V : Scheme.{u}} (hV : B.Contains V) (v : V ⟶ X) := siteObject B X hX' hV v
  let M {V V' : Scheme.{u}} {hV : B.Contains V} {hV' : B.Contains V'} {v : V ⟶ X} {v' : V' ⟶ X}
      (g : V ⟶ V') (w : g ≫ v' = v) : O hV v ⟶ O hV' v' :=
    Over.homMk (ObjectProperty.homMk g) (ObjectProperty.hom_ext _ w)
  let F₁ : O (hB Y₁ (by simp)) f₁ ⟶ O hX' (𝟙 X) := M f₁ (Category.comp_id f₁)
  let F₂ : O (hB Y₂ (by simp)) f₂ ⟶ O hX' (𝟙 X) := M f₂ (Category.comp_id f₂)
  let F : O (hB T (by simp)) t ⟶ O hX' (𝟙 X) := M t (Category.comp_id t)
  let Z₁ : O (hB Z (by simp)) (z₁ ≫ f₁) ⟶ O (hB Y₁ (by simp)) f₁ := M z₁ rfl
  let Z₂ : O (hB Z (by simp)) (z₁ ≫ f₁) ⟶ O (hB Y₂ (by simp)) f₂ := M z₂ hZ.w.symm
  let U₁ : O (hB U (by simp)) (u₁ ≫ f₁) ⟶ O (hB Y₁ (by simp)) f₁ := M u₁ rfl
  let U₂ : O (hB U (by simp)) (u₁ ≫ f₁) ⟶ O (hB T (by simp)) t := M u₂ hU.w.symm
  let Q : O (hB W (by simp)) (q ≫ z₁ ≫ f₁) ⟶ O (hB Z (by simp)) (z₁ ≫ f₁) := M q rfl
  let S' : O (hB W (by simp)) (q ≫ z₁ ≫ f₁) ⟶ O (hB U (by simp)) (u₁ ≫ f₁) :=
    M s (by rw [← Category.assoc, ← hW.w, Category.assoc])
  have sq {a b c d : BigFppfOver B X hX'} {f : a ⟶ b} {g : a ⟶ c} {h : b ⟶ d} {i : c ⟶ d}
      (h' : IsPullback ((toScheme B X hX').map f) ((toScheme B X hX').map g)
        ((toScheme B X hX').map h) ((toScheme B X hX').map i)) : IsPullback f g h i :=
    IsPullback.of_map (toScheme B X hX')
      ((toScheme B X hX').map_injective (by simpa only [Functor.map_comp] using h'.w)) h'
  have : QuasiSeparatedSpace ((toScheme B X hX').obj (O (hB Y₁ (by simp)) f₁)) := hY₁
  have : QuasiSeparatedSpace ((toScheme B X hX').obj (O (hB U (by simp)) (u₁ ≫ f₁))) := hU'
  exact isRelativelyPerfectOver_derivedPullback_of_isPullback_site (f₁ := F₁) (f₂ := F₂) (t := F)
    (z₁ := Z₁) (z₂ := Z₂) (u₁ := U₁) (u₂ := U₂) (q := Q) (s := S')
    (hX := hX) (hT := hT) (hf₁ := hf₁) (hf₂ := hf₂) (hfl := hfl) (sq hZ) (sq hU) (sq hW) hE

/-- The derived pullback along a flat morphism of Noetherian schemes preserves the bounded complexes
with coherent cohomology. -/
theorem boundedCoherentDerived_derivedPullback_of_flat {U X : Scheme.{u}} (s : U ⟶ X) [Flat s]
    [AlgebraicGeometry.IsNoetherian U]
    {E : DerivedCategory X.Modules} (hE : boundedCoherentDerived _ E) :
    boundedCoherentDerived _ ((derivedPullbackModules s).obj E) := by
  let e (j : ℤ) := (homologyDerivedPullbackIso s j).app E
  have hz {j : ℤ} (h : IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj E)) :
      IsZero ((DerivedCategory.homologyFunctor U.Modules j).obj
        ((derivedPullbackModules s).obj E)) :=
    ((Scheme.Modules.pullback s).map_isZero h).of_iso (e j)
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hc⟩ := hE
  refine ⟨⟨⟨a, fun j hj ↦ hz (ha j hj)⟩, b, fun j hj ↦ hz (hb j hj)⟩, fun j ↦ ?_⟩
  have := hc j
  have := isWeakSerreClass_coherentModules U
  exact ObjectProperty.prop_of_iso (P := fun M : U.Modules ↦ M.IsCoherent) (e j).symm
    (isCoherent_pullback s _)

/-- Let $A$ and $B$ be bounded complexes with coherent cohomology on Noetherian schemes $Z'$ and
$Z$, and let $g \colon Z' \to Z$ be a morphism. If $A$ is relatively perfect over $Z$, then
$A \otimes^{\mathbf{L}} \mathbf{L}g^*B$ is bounded with coherent cohomology. -/
theorem boundedCoherentDerived_tensor_derivedPullback {Z' Z : Scheme.{u}} (g : Z' ⟶ Z)
    [AlgebraicGeometry.IsNoetherian Z'] [AlgebraicGeometry.IsNoetherian Z]
    {A : DerivedCategory Z'.Modules} (hA : IsRelativelyPerfectOver g A)
    (hAc : boundedCoherentDerived _ A) {B : DerivedCategory Z.Modules}
    (hB : boundedCoherentDerived _ B) :
    boundedCoherentDerived _ (((derivedTensorProductFunctor Z'.toRingedSpace.sheaf).obj A).obj
      ((derivedPullbackModules g).obj B)) := by
  have h := hA.2 B ⟨hB.1, boundedCoherentDerived_le_isQuasicoherent _ _ hB⟩
  have h' := RingedSpace.isPseudoCoherent_derivedTensorProduct Z'.toRingedSpace
    (DCAG.Cohomology.TorAmplitude.derTensor Z'.toRingedSpace) A _
    (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent _ A hAc)
    (DerivedFibreBetti.isPseudoCoherent_derivedPullback g B
      (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent _ B hB))
  exact ⟨h.1, fun i ↦ isCoherent_homology_of_isPseudoCoherentFrom Z' _ i h.2
    (h'.isPseudoCoherentFrom i) i le_rfl⟩

end DCAG.IntegralTransform
