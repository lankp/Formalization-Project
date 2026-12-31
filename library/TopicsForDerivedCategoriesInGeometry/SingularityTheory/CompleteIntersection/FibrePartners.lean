/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperYoneda
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf.ContainingSet
public import SchemeTheory.TopologiesOnSchemes.ResidueFieldInBigSite
public import SchemeTheory.Varieties.EulerChar.CohomologyLinear
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeFourierMukai
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.RelativelyPerfectFree
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Partners
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Basic
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Defs
public import TriangulatedCategories.Basic

/-!
# The fibres of Fourier–Mukai partners

Let $f_i \colon Y_i \to S$, $i = 1, 2$, be proper flat morphisms to a Noetherian scheme that are
Fourier–Mukai $S$-partners.  For every $s \in S$ the fibres $Y_{1,s}$ and $Y_{2,s}$ are
Fourier–Mukai $\kappa(s)$-partners ([GL26, Corollary 12.5 (1)]); in particular there is an exact
$\kappa(s)$-linear equivalence $D^b_{\mathrm{coh}}(Y_{1,s}) \to D^b_{\mathrm{coh}}(Y_{2,s})$.

## Main results

* `DCAG.CompleteIntersection.exists_linear_equivalence_fiber_of_areFourierMukaiPartners`.

## Implementation notes

[GL26, Corollary 12.5 (1)] is a statement about algebraic spaces on a big fppf site.  A site
containing $S$, $Y_1$ and $Y_2$ also contains their fibre products over $S$, the spectra of the
residue fields of $S$ and the fibres.

## References

* [GL26], Corollary 12.5 (1)
* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, §2.7
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver
open DCAG.AlgebraicSpace DCAG.BaseChange DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.CompleteIntersection

/-- The base change of a scheme proper over `Y` to a Noetherian scheme over `Y` is Noetherian. -/
private theorem isNoetherian_pullback {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y)
    [AlgebraicGeometry.IsNoetherian Z] [AlgebraicGeometry.IsProper f] :
    AlgebraicGeometry.IsNoetherian (pullback f g) :=
  isNoetherian_of_locallyOfFiniteType (pullback.snd f g)

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A proper morphism of schemes in the site is proper as a morphism of algebraic spaces. -/
private theorem isProperHom_schemeSpaceMap {U V : BigFppfOver B S hS} (φ : U ⟶ V)
    [h : AlgebraicGeometry.IsProper ((toScheme B S hS).map φ)] :
    IsProperHom (schemeSpaceMap φ) :=
  (Space.isProper_yoneda_map_iff B S hS φ).2 h

/-- A flat morphism of schemes in the site is flat as a morphism of algebraic spaces. -/
private theorem isFlatHom_schemeSpaceMap {U V : BigFppfOver B S hS} (φ : U ⟶ V)
    [h : Flat ((toScheme B S hS).map φ)] : IsFlatHom (schemeSpaceMap φ) :=
  (holdsOnEveryEtaleChart_yoneda_map_iff (B := B) (S := S) (hS := hS)
    Flat.isEtaleLocalOnSourceAndTarget φ).2 h

variable {T₁ T₂ P Q : BigFppfOver B S hS} (f₁ : T₁ ⟶ P) (f₂ : T₂ ⟶ P) (t : Q ⟶ P)

/-- Schemes over a Noetherian scheme `P`, proper over it, that are Fourier–Mukai `P`-partners are
Fourier–Mukai `P`-partners as algebraic spaces. -/
theorem areFourierMukaiPartners_schemeSpaceMap
    [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj P)]
    [AlgebraicGeometry.IsProper ((toScheme B S hS).map f₁)]
    [AlgebraicGeometry.IsProper ((toScheme B S hS).map f₂)]
    (h : AreFourierMukaiPartners ((toScheme B S hS).map f₁) ((toScheme B S hS).map f₂)) :
    Openness.AreFourierMukaiPartners (schemeSpaceMap f₁) (schemeSpaceMap f₂) := by
  obtain ⟨E, hE, h, hΦ⟩ := CompleteIntersection.areFourierMukaiPartners_iff.1 h
  have hT₁ : IsNoetherian ((toScheme B S hS).obj T₁) :=
    isNoetherian_of_locallyOfFiniteType ((toScheme B S hS).map f₁)
  have hT₂ : IsNoetherian ((toScheme B S hS).obj T₂) :=
    isNoetherian_of_locallyOfFiniteType ((toScheme B S hS).map f₂)
  have : IsNoetherian (pullback ((toScheme B S hS).map f₁) ((toScheme B S hS).map f₂)) :=
    isNoetherian_pullback ((toScheme B S hS).map f₁) ((toScheme B S hS).map f₂)
  have hEq := boundedCoherentDerived_le_isQuasicoherent _ E hE
  have hK := (dbCoh_schemeKernel_iff f₁ f₂ E hEq).2 hE
  have hY₁ := isNoetherian_yoneda_of_isNoetherian T₁
  have hY₂ := isNoetherian_yoneda_of_isNoetherian T₂
  have hf₁ := isProperHom_schemeSpaceMap f₁
  have hf₂ := isProperHom_schemeSpaceMap f₂
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd (schemeSpaceMap f₁)
    (schemeSpaceMap f₂)) hY₂ (isProperHom_snd hf₁)
  exact Openness.areFourierMukaiPartners_iff.2 ⟨schemeKernel f₁ f₂ E, hK,
    ((Invariance.isEquivalenceOn_transformOver_tfae _ _ hY₁
    hY₂ hf₁ hf₂ (dminusCoh_of_isPseudoCoherent hW hK.dqc hK.isPseudoCoherent)).out 1 3).2
      ((isEquivalenceOn_transformOver_schemeKernel_iff f₁ f₂ E hEq).2
        (CategoricalPreliminaries.isEquivalenceOn_iff_exists.2 ⟨fun M hM ↦ h ⟨M, hM⟩, hΦ⟩))⟩

/-- The base change of a proper morphism to a Noetherian scheme is Noetherian. -/
private lemma isNoetherian_toScheme_obj_fibreProduct {X P Q : BigFppfOver B S hS} (f : X ⟶ P)
    (t : Q ⟶ P) [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj Q)]
    [AlgebraicGeometry.IsProper ((toScheme B S hS).map f)] :
    AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj (BigFppfOver.fibreProduct f t)) := by
  rw [BigFppfOver.toScheme_obj_fibreProduct]
  exact isNoetherian_pullback ((toScheme B S hS).map f) ((toScheme B S hS).map t)

/-- Let `T₁`, `T₂` be proper and flat over a Noetherian scheme `P` and Fourier–Mukai `P`-partners,
and let `Q ⟶ P` be a morphism of Noetherian schemes with `Q` a scheme over `Spec k`.  Then there
is an exact `k`-linear equivalence `D^b_coh(T₁ ×_P Q) ⥤ D^b_coh(T₂ ×_P Q)`, by
[GL26, Corollary 12.5 (1)]. -/
theorem exists_linear_equivalence_fibreProduct
    (k : Type u) [CommRing k] (p : (toScheme B S hS).obj Q ⟶ Spec (.of k))
    [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj P)]
    [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj Q)]
    [AlgebraicGeometry.IsProper ((toScheme B S hS).map f₁)] [Flat ((toScheme B S hS).map f₁)]
    [AlgebraicGeometry.IsProper ((toScheme B S hS).map f₂)] [Flat ((toScheme B S hS).map f₂)]
    {π₁ : (toScheme B S hS).obj (BigFppfOver.fibreProduct f₁ t) ⟶ Spec (.of k)}
    {π₂ : (toScheme B S hS).obj (BigFppfOver.fibreProduct f₂ t) ⟶ Spec (.of k)}
    (hπ₁ : (toScheme B S hS).map (BigFppfOver.fibreProductSnd f₁ t) ≫ p = π₁)
    (hπ₂ : (toScheme B S hS).map (BigFppfOver.fibreProductSnd f₂ t) ≫ p = π₂)
    (h : AreFourierMukaiPartners ((toScheme B S hS).map f₁) ((toScheme B S hS).map f₂)) :
    ∃ (Φ : BoundedCoherentDerived ((toScheme B S hS).obj (BigFppfOver.fibreProduct f₁ t)) ⥤
        BoundedCoherentDerived ((toScheme B S hS).obj (BigFppfOver.fibreProduct f₂ t)))
      (_ : Φ.CommShift ℤ), Φ.IsTriangulated ∧ Φ.IsEquivalence ∧
        (letI : Linear k ((toScheme B S hS).obj (BigFppfOver.fibreProduct f₁ t)).Modules :=
          AlgebraicGeometry.modulesLinear k (Over.mk π₁)
         letI : Linear k ((toScheme B S hS).obj (BigFppfOver.fibreProduct f₂ t)).Modules :=
          AlgebraicGeometry.modulesLinear k (Over.mk π₂)
         Φ.Linear k) := by
  subst hπ₁ hπ₂
  have hQ := isNoetherian_yoneda_of_isNoetherian Q
  have hf₁ := isProperHom_schemeSpaceMap f₁
  have hf₂ := isProperHom_schemeSpaceMap f₂
  obtain ⟨K, hK, hΦ⟩ := Openness.areFourierMukaiPartners_iff.1 <|
    Openness.areFourierMukaiPartners_baseChange (schemeSpaceMap f₁) (schemeSpaceMap f₂)
    (schemeSpaceMap t)
    (isNoetherian_yoneda_of_isNoetherian P) hQ hf₁ (isFlatHom_schemeSpaceMap f₁) hf₂
    (isFlatHom_schemeSpaceMap f₂) (areFourierMukaiPartners_schemeSpaceMap f₁ f₂ h)
  have hq₁ : IsProperHom (pullback.snd (schemeSpaceMap f₁) (schemeSpaceMap t)) :=
    isProperHom_snd hf₁
  have hq₂ : IsProperHom (pullback.snd (schemeSpaceMap f₂) (schemeSpaceMap t)) :=
    isProperHom_snd hf₂
  have hY₁ := isNoetherianSpace_of_isProperHom _ hQ hq₁
  have hY₂ := isNoetherianSpace_of_isProperHom _ hQ hq₂
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd (pullback.snd (schemeSpaceMap f₁)
    (schemeSpaceMap t)) (pullback.snd (schemeSpaceMap f₂) (schemeSpaceMap t))) hY₂
    (isProperHom_snd hq₁)
  have := isNoetherian_toScheme_obj_fibreProduct f₁ t
  have := isNoetherian_toScheme_obj_fibreProduct f₂ t
  exact exists_linear_equivalence_boundedCoherentDerived k p _ _ _ _ (𝟙 _)
    (schemeSpaceFibreProductIso f₁ t) (schemeSpaceFibreProductIso f₂ t)
    (by rw [schemeSpaceFibreProductIso_eq, Category.comp_id, IsPullback.isoPullback_hom_snd])
    (by rw [schemeSpaceFibreProductIso_eq, Category.comp_id, IsPullback.isoPullback_hom_snd]) K
    (((Invariance.isEquivalenceOn_transformOver_tfae _ _ hY₁ hY₂ hq₁ hq₂
      (dminusCoh_of_isPseudoCoherent hW hK.dqc hK.isPseudoCoherent)).out 1 3).1 hΦ)

/-- **The fibres of Fourier–Mukai partners have equivalent derived categories**: let
$f_i \colon Y_i \to S$, $i = 1, 2$, be proper flat morphisms to a Noetherian scheme that are
Fourier–Mukai $S$-partners.  Then for every $s \in S$ there is an exact $\kappa(s)$-linear
equivalence $D^b_{\mathrm{coh}}(Y_{1,s}) \to D^b_{\mathrm{coh}}(Y_{2,s})$, by
[GL26, Corollary 12.5 (1)]. -/
theorem exists_linear_equivalence_fiber_of_areFourierMukaiPartners {S Y₁ Y₂ : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian S] (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)
    [AlgebraicGeometry.IsProper f₁] [Flat f₁] [AlgebraicGeometry.IsProper f₂] [Flat f₂]
    (h : AreFourierMukaiPartners f₁ f₂) (s : S) :
    ∃ (Φ : BoundedCoherentDerived (f₁.fiber s) ⥤ BoundedCoherentDerived (f₂.fiber s))
      (_ : Φ.CommShift ℤ), Φ.IsTriangulated ∧ Φ.IsEquivalence ∧
        (letI := modulesLinearOverField (S.residueField s) (f₁.fiberToSpecResidueField s)
         letI := modulesLinearOverField (S.residueField s) (f₂.fiberToSpecResidueField s)
         Φ.Linear (S.residueField s)) := by
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing {S, Y₁, Y₂}
  have hS : B.Contains S := hB S (by simp)
  have hκ : B.Contains (Spec (S.residueField s)) := B.contains_spec_residueField hS s
  let P := siteObject B S hS hS (𝟙 S)
  let F₁ : siteObject B S hS (hB Y₁ (by simp)) f₁ ⟶ P :=
    Over.homMk (ObjectProperty.homMk f₁) (ObjectProperty.hom_ext _ (Category.comp_id f₁))
  let F₂ : siteObject B S hS (hB Y₂ (by simp)) f₂ ⟶ P :=
    Over.homMk (ObjectProperty.homMk f₂) (ObjectProperty.hom_ext _ (Category.comp_id f₂))
  let t : siteObject B S hS hκ (S.fromSpecResidueField s) ⟶ P :=
    Over.homMk (ObjectProperty.homMk (S.fromSpecResidueField s))
      (ObjectProperty.hom_ext _ (Category.comp_id _))
  have : IsNoetherian ((toScheme B S hS).obj P) := ‹IsNoetherian S›
  have : IsNoetherian ((toScheme B S hS).obj (siteObject B S hS hκ (S.fromSpecResidueField s))) :=
    inferInstanceAs (IsNoetherian (Spec (S.residueField s)))
  have : AlgebraicGeometry.IsProper ((toScheme B S hS).map F₁) := ‹AlgebraicGeometry.IsProper f₁›
  have : AlgebraicGeometry.IsProper ((toScheme B S hS).map F₂) := ‹AlgebraicGeometry.IsProper f₂›
  have : Flat ((toScheme B S hS).map F₁) := ‹Flat f₁›
  have : Flat ((toScheme B S hS).map F₂) := ‹Flat f₂›
  exact exists_linear_equivalence_fibreProduct F₁ F₂ t (S.residueField s) (𝟙 _)
    (Category.comp_id _) (Category.comp_id _) h

end DCAG.CompleteIntersection
