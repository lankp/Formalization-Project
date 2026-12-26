/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.IntegralTransform.ProjectiveEquivalence
import FourierMukai.Invariance.ProperSpaces
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Fibres.DimensionSemicontinuity

/-!
# Derived equivalent projective schemes

If `D^b_coh(Y₁)` and `D^b_coh(Y₂)` are equivalent by an exact `k`-linear functor, for projective
schemes `Y₁` and `Y₂` over a field `k`, then `Y₁` and `Y₂` are Fourier–Mukai partners
([Bal09, Theorem 7.13]), so [Lan26k, Theorem 1.2] applies to them.

## Main results

* `FourierMukai.Invariance.exists_isEquivalenceOn_transformOver_of_areFourierMukaiPartners`: schemes
  that are Fourier–Mukai partners represent algebraic spaces that are Fourier–Mukai partners.
* `…dimension_eq_and_connectedComponents_and_isCohenMacaulay_iff_of_isProjective`:
  [Lan26k, Corollary 1.3].
* `FourierMukai.Invariance.topologicalKrullDim_eq_of_isProjective`: its last sentence.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Corollary 1.3.
* [Bal09, Theorem 7.13]
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver
open FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries
  FourierMukai.IntegralTransform
open FourierMukai.CompleteIntersection

universe u

namespace FourierMukai.Invariance

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Fourier–Mukai partners `T₁`, `T₂` over `P` among Noetherian schemes represent algebraic spaces
that are Fourier–Mukai partners over the space represented by `P`. -/
theorem exists_isEquivalenceOn_transformOver_of_areFourierMukaiPartners
    {T₁ T₂ P : BigFppfOver B S hS} (f : T₁ ⟶ P) (g : T₂ ⟶ P)
    [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj T₁)]
    [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj T₂)]
    [AlgebraicGeometry.IsNoetherian
      (pullback ((toScheme B S hS).map f) ((toScheme B S hS).map g))]
    (h : AreFourierMukaiPartners ((toScheme B S hS).map f) ((toScheme B S hS).map g)) :
    ∃ E : D B S hS (pullback (schemeSpaceMap f) (schemeSpaceMap g)), DbCoh _ E ∧
      IsEquivalenceOn (DbCoh (schemeSpace T₁)) (DbCoh (schemeSpace T₂))
        (transformOver (schemeSpaceMap f) (schemeSpaceMap g) E) := by
  obtain ⟨E, hE, h₁, h₂⟩ := h
  have hE' := boundedCoherentDerived_le_isQuasicoherent _ E hE
  exact ⟨schemeKernel f g E, (dbCoh_schemeKernel_iff f g E hE').2 hE,
    (isEquivalenceOn_transformOver_schemeKernel_iff f g E hE').2
      ⟨fun M hM ↦ h₁ ⟨M, hM⟩, h₂⟩⟩

variable {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}

/-- **Corollary 1.3** (`cor:intro_projective`): the conclusions of
`dimension_eq_and_connectedComponents_and_isCohenMacaulay_iff` for projective schemes `Y₁` and `Y₂`
over a field `k` with an exact `k`-linear equivalence `D^b_coh(Y₁) ⥤ D^b_coh(Y₂)`.

Source statement: "Let $Y_1$ and $Y_2$ be projective schemes over a field $k$. Suppose there exists
an exact $k$-linear equivalence $D^b_{\operatorname{coh}}(Y_1)\to D^b_{\operatorname{coh}}(Y_2)$.
Then the conclusions of Theorem 1.2 hold for $Y_1$ and $Y_2$. In particular, $\dim Y_1=\dim Y_2$."

The schemes are objects of a big fppf site, which can be chosen to contain two given schemes
(`AlgebraicGeometry.BigFppfSite.exists_containing`), and the conclusions are those for the algebraic
spaces they represent. The last sentence, for schemes alone, is
`topologicalKrullDim_eq_of_isProjective`. -/
@[paper Lan26k "cor:intro_projective"]
theorem dimension_eq_and_connectedComponents_and_isCohenMacaulay_iff_of_isProjective
    {Y₁ Y₂ : BigFppfOver B S hS} (f₁ : Y₁ ⟶ AlgebraicSpace.fieldObject hS hk σ)
    (f₂ : Y₂ ⟶ AlgebraicSpace.fieldObject hS hk σ)
    (hf₁ : IsProjective ((toScheme B S hS).map f₁)) (hf₂ : IsProjective ((toScheme B S hS).map f₂))
    (Φ : BoundedCoherentDerived ((toScheme B S hS).obj Y₁) ⥤
      BoundedCoherentDerived ((toScheme B S hS).obj Y₂))
    [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.IsEquivalence]
    (hΦ : letI := modulesLinearOverField k ((toScheme B S hS).map f₁)
      letI := modulesLinearOverField k ((toScheme B S hS).map f₂)
      Φ.Linear k) :
    dimension B S hS (schemeSpace Y₁).1 (schemeSpace Y₁).2 =
      dimension B S hS (schemeSpace Y₂).1 (schemeSpace Y₂).2 ∧
    (∃ e : ConnectedComponents (Pts (schemeSpace Y₁)) ≃ ConnectedComponents (Pts (schemeSpace Y₂)),
      ∀ (c : ConnectedComponents (Pts (schemeSpace Y₁))) {C₁ C₂ : AlgebraicSpaces B S hS}
        (j₁ : C₁ ⟶ schemeSpace Y₁) (j₂ : C₂ ⟶ schemeSpace Y₂),
        IsOpenImmersion B S hS j₁.hom → IsOpenImmersion B S hS j₂.hom →
        Set.range (ptsMap j₁) = ConnectedComponents.mk ⁻¹' {c} →
        Set.range (ptsMap j₂) = ConnectedComponents.mk ⁻¹' {e c} →
        (∃ F : D B S hS (pullback (j₁ ≫ schemeSpaceMap f₁) (j₂ ≫ schemeSpaceMap f₂)), DbCoh _ F ∧
          IsEquivalenceOn (DbCoh C₁) (DbCoh C₂)
            (transformOver (j₁ ≫ schemeSpaceMap f₁) (j₂ ≫ schemeSpaceMap f₂) F)) ∧
        dimension B S hS C₁.1 C₁.2 = dimension B S hS C₂.1 C₂.2 ∧
        {d | ∃ x : Pts C₁, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d} =
          {d | ∃ x : Pts C₂, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d}) ∧
    (AlgebraicSpace.IsCohenMacaulay (schemeSpace Y₁) ↔ AlgebraicSpace.IsCohenMacaulay
      (schemeSpace Y₂)) ∧
    ((AlgebraicSpace.IsCohenMacaulay (schemeSpace Y₁) ∧ IsEquidimensional (schemeSpace Y₁)) ↔
      (AlgebraicSpace.IsCohenMacaulay (schemeSpace Y₂) ∧ IsEquidimensional (schemeSpace Y₂))) := by
  have h₁ : AlgebraicGeometry.IsProper ((toScheme B S hS).map f₁) := hf₁.isProper
  have h₂ : AlgebraicGeometry.IsProper ((toScheme B S hS).map f₂) := hf₂.isProper
  have hP : AlgebraicGeometry.IsNoetherian
    ((toScheme B S hS).obj (AlgebraicSpace.fieldObject hS hk σ)) :=
    inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec (.of k)))
  have : AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj Y₁) :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian ((toScheme B S hS).map f₁)
      __ := QuasiCompact.compactSpace_of_compactSpace ((toScheme B S hS).map f₁) }
  have : AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj Y₂) :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian ((toScheme B S hS).map f₂)
      __ := QuasiCompact.compactSpace_of_compactSpace ((toScheme B S hS).map f₂) }
  have : AlgebraicGeometry.IsNoetherian
      (pullback ((toScheme B S hS).map f₁) ((toScheme B S hS).map f₂)) :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd _ ((toScheme B S hS).map f₂))
      __ := QuasiCompact.compactSpace_of_compactSpace
        (pullback.snd _ ((toScheme B S hS).map f₂)) }
  obtain ⟨E, hE, h⟩ := exists_isEquivalenceOn_transformOver_of_areFourierMukaiPartners f₁ f₂
    (areFourierMukaiPartners_of_isEquivalence k _ _ hf₁ hf₂ Φ hΦ)
  exact dimension_eq_and_connectedComponents_and_isCohenMacaulay_iff
    ((Space.isProper_yoneda_map_iff B S hS f₁).2 h₁)
    ((Space.isProper_yoneda_map_iff B S hS f₂).2 h₂) hE h

/-- Projective schemes `Y₁` and `Y₂` over a field `k` with an exact `k`-linear equivalence
`D^b_coh(Y₁) ⥤ D^b_coh(Y₂)` have the same Krull dimension: the last sentence of
[Lan26k, Corollary 1.3]. -/
theorem topologicalKrullDim_eq_of_isProjective {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
    (f₂ : Y₂ ⟶ Spec (.of k)) (hf₁ : IsProjective f₁) (hf₂ : IsProjective f₂)
    (Φ : BoundedCoherentDerived Y₁ ⥤ BoundedCoherentDerived Y₂)
    [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.IsEquivalence]
    (hΦ : letI := modulesLinearOverField k f₁
      letI := modulesLinearOverField k f₂
      Φ.Linear k) :
    topologicalKrullDim Y₁ = topologicalKrullDim Y₂ := by
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing.{u} {Spec (.of k), Y₁, Y₂}
  have hS : B.Contains (Spec (.of k)) := hB _ (by simp)
  have hY₁ : B.Contains Y₁ := hB _ (by simp)
  have hY₂ : B.Contains Y₂ := hB _ (by simp)
  let F₁ : siteObject B _ hS hY₁ f₁ ⟶ AlgebraicSpace.fieldObject hS hS (𝟙 _) :=
    Over.homMk (ObjectProperty.homMk f₁) (ObjectProperty.hom_ext _ (Category.comp_id f₁))
  let F₂ : siteObject B _ hS hY₂ f₂ ⟶ AlgebraicSpace.fieldObject hS hS (𝟙 _) :=
    Over.homMk (ObjectProperty.homMk f₂) (ObjectProperty.hom_ext _ (Category.comp_id f₂))
  have h := (dimension_eq_and_connectedComponents_and_isCohenMacaulay_iff_of_isProjective F₁ F₂
    hf₁ hf₂ Φ hΦ).1
  exact (dimension_yoneda_eq_topologicalKrullDim B _ hS _).symm.trans
    (h.trans (dimension_yoneda_eq_topologicalKrullDim B _ hS _))

end FourierMukai.Invariance
