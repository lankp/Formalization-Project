/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.ProjectiveSchemes

/-!
# Invariants of Fourier–Mukai partners among proper schemes

Let `Y₁` and `Y₂` be schemes that are proper over a field and Fourier–Mukai partners.  Then `Y₁` is
connected if and only if `Y₂` is, they have the same Krull dimension, and `Y₁` is Cohen–Macaulay and
equidimensional if and only if `Y₂` is.  These are the statements of [Lan26k] on algebraic spaces,
for the spaces that `Y₁` and `Y₂` represent.

## Main results

* `DCAG.Invariance.isCohenMacaulay_schemeSpace_iff`: the space represented by a scheme is
  Cohen–Macaulay if and only if the scheme is.
* `DCAG.CompleteIntersection.AreFourierMukaiPartners.connectedSpace`,
  `DCAG.CompleteIntersection.AreFourierMukaiPartners.topologicalKrullDim_eq` and
  `DCAG.CompleteIntersection.AreFourierMukaiPartners.isCohenMacaulay_and_equidimensional`.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Remark 2.3, Corollary 6.5 and
  Propositions 6.12 and 6.15.

## Tags

scheme, Fourier–Mukai partner, Cohen–Macaulay, equidimensional, connected
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver TopologicalSpace
open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.IntegralTransform
open DCAG.CompleteIntersection

universe u

/-- A space whose connected components are a subsingleton is preconnected. -/
theorem PreconnectedSpace.of_subsingleton_connectedComponents {X : Type*} [TopologicalSpace X]
    [Subsingleton (ConnectedComponents X)] : PreconnectedSpace X := by
  refine preconnectedSpace_of_forall_constant fun f hf x y ↦ ?_
  have h := congrArg hf.connectedComponentsLift (Subsingleton.elim
    (ConnectedComponents.mk x) (ConnectedComponents.mk y))
  simpa using h

namespace DCAG.Invariance

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The algebraic space represented by a locally Noetherian scheme is Cohen–Macaulay if and only if
the scheme is ([Stacks, Tag 02IP]). -/
theorem isCohenMacaulay_schemeSpace_iff (U : BigFppfOver B S hS)
    [IsLocallyNoetherian ((toScheme B S hS).obj U)] :
    AlgebraicSpace.IsCohenMacaulay (schemeSpace U) ↔
      AlgebraicGeometry.IsCohenMacaulay ((toScheme B S hS).obj U) := by
  have hN : HasEtaleLocalProperty B S hS (schemeSpace U).1
      (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) :=
    hasEtaleLocalProperty_of_representable B S hS _ _ U (Iso.refl _) inferInstance
  have h (u : (toScheme B S hS).obj U) :
      IsCohenMacaulayAt (schemeSpace U) ((schemePointsHomeomorph B S hS U).symm u) ↔
        IsCohenMacaulayLocalRing (((toScheme B S hS).obj U).presheaf.stalk u) :=
    (isCohenMacaulayAt_iff_of_chartPoint hN
      (presheaf_etale_of_iso B S hS (Iso.refl (yoneda.obj U)))
      (chartPoint_iff.2 (congrFun (pointsMap_id B S hS _) _))).trans
        (isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay _).symm
  have h' : AlgebraicGeometry.IsCohenMacaulay ((toScheme B S hS).obj U) ↔ IsLocallyNoetherian _ ∧
      ∀ x, ∃ h : IsNoetherianRing (((toScheme B S hS).obj U).presheaf.stalk x),
        @IsCohenMacaulayLocalRing (((toScheme B S hS).obj U).presheaf.stalk x) _ h _ :=
    (isCohenMacaulay_tfae_stalk _).out 1 2
  refine ((schemePointsHomeomorph B S hS U).symm.surjective.forall.trans ?_).trans h'.symm
  exact ⟨fun H ↦ ⟨inferInstance, fun x ↦ ⟨inferInstance, (h x).1 (H x)⟩⟩,
    fun H x ↦ (h x).2 (H.2 x).2⟩

/-- Let `T₁` be a connected scheme.  If the spaces represented by `T₁` and `T₂` have as many
connected components and the second one has a point, then `T₂` is connected. -/
private theorem connectedSpace_of_equiv {T₁ T₂ : BigFppfOver B S hS}
    [ConnectedSpace ((toScheme B S hS).obj T₁)]
    (e : ConnectedComponents (Pts (schemeSpace T₁)) ≃ ConnectedComponents (Pts (schemeSpace T₂)))
    (h : Nonempty (Pts (schemeSpace T₁)) → Nonempty (Pts (schemeSpace T₂))) :
    ConnectedSpace ((toScheme B S hS).obj T₂) := by
  have : ConnectedSpace (Pts (schemeSpace T₁)) :=
    (schemePointsHomeomorph B _ hS T₁).symm.surjective.connectedSpace
      (schemePointsHomeomorph B _ hS T₁).symm.continuous
  have := e.symm.subsingleton
  have hp : PreconnectedSpace (Pts (schemeSpace T₂)) := .of_subsingleton_connectedComponents
  have : ConnectedSpace (points B _ hS (yoneda.obj T₂)) := { hp with toNonempty := h inferInstance }
  exact (schemePointsHomeomorph B _ hS T₂).surjective.connectedSpace
    (schemePointsHomeomorph B _ hS T₂).continuous

end DCAG.Invariance

namespace DCAG.CompleteIntersection.AreFourierMukaiPartners

open DCAG.Invariance

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]

/-- The invariants of partners among schemes, in one statement. -/
private theorem invariants (h : AreFourierMukaiPartners f₁ f₂) :
    (ConnectedSpace Y₁ → ConnectedSpace Y₂) ∧ topologicalKrullDim Y₁ = topologicalKrullDim Y₂ ∧
      (AlgebraicGeometry.IsCohenMacaulay Y₁ ∧ Equidimensional Y₁ →
        AlgebraicGeometry.IsCohenMacaulay Y₂ ∧ Equidimensional Y₂) := by
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing.{u} {Spec (.of k), Y₁, Y₂}
  have hS : B.Contains (Spec (.of k)) := hB _ (by simp)
  let F₁ : siteObject B _ hS (hB Y₁ (by simp)) f₁ ⟶ AlgebraicSpace.fieldObject hS hS (𝟙 _) :=
    Over.homMk (ObjectProperty.homMk f₁) (ObjectProperty.hom_ext _ (Category.comp_id f₁))
  let F₂ : siteObject B _ hS (hB Y₂ (by simp)) f₂ ⟶ AlgebraicSpace.fieldObject hS hS (𝟙 _) :=
    Over.homMk (ObjectProperty.homMk f₂) (ObjectProperty.hom_ext _ (Category.comp_id f₂))
  let T₁ := siteObject B _ hS (hB Y₁ (by simp)) f₁
  let T₂ := siteObject B _ hS (hB Y₂ (by simp)) f₂
  have hN₁ : AlgebraicGeometry.IsNoetherian Y₁ := isNoetherian_of_locallyOfFiniteType f₁
  have hN₂ : AlgebraicGeometry.IsNoetherian Y₂ := isNoetherian_of_locallyOfFiniteType f₂
  have hN : AlgebraicGeometry.IsNoetherian (pullback f₁ f₂) :=
    isNoetherian_of_locallyOfFiniteType (pullback.snd f₁ f₂)
  have : AlgebraicGeometry.IsNoetherian ((toScheme B _ hS).obj T₁) := hN₁
  have : AlgebraicGeometry.IsNoetherian ((toScheme B _ hS).obj T₂) := hN₂
  have : AlgebraicGeometry.IsNoetherian
      (pullback ((toScheme B _ hS).map F₁) ((toScheme B _ hS).map F₂)) := hN
  obtain ⟨E, hE, hΦ⟩ := exists_isEquivalenceOn_transformOver_of_areFourierMukaiPartners F₁ F₂ h
  have h₁ := (Space.isProper_yoneda_map_iff B _ hS F₁).2 ‹_›
  have h₂ := (Space.isProper_yoneda_map_iff B _ hS F₂).2 ‹_›
  refine ⟨fun _ ↦ ?_, ?_, ?_⟩
  · have : ConnectedSpace ((toScheme B _ hS).obj T₁) := ‹ConnectedSpace Y₁›
    obtain ⟨e, -⟩ := exists_equiv_connectedComponents_of_isEquivalenceOn h₁ h₂ hE hΦ
    exact connectedSpace_of_equiv e (nonempty_pts_iff_of_isEquivalenceOn hΦ).1
  · exact (dimension_yoneda_eq_topologicalKrullDim B _ hS _).symm.trans
      ((dimension_eq_of_isEquivalenceOn h₁ h₂ hE hΦ).trans
        (dimension_yoneda_eq_topologicalKrullDim B _ hS _))
  · have h := isCohenMacaulay_and_isEquidimensional_iff_of_isEquivalenceOn h₁ h₂ hE hΦ
    exact ((and_congr (isCohenMacaulay_schemeSpace_iff T₁)
      (isEquidimensional_yonedaSpace_iff (U := T₁) f₁)).symm.trans (h.trans
        (and_congr (isCohenMacaulay_schemeSpace_iff T₂)
          (isEquidimensional_yonedaSpace_iff (U := T₂) f₂)))).1

/-- **A Fourier–Mukai partner of a connected scheme is connected**, for schemes that are proper
over a field ([Lan26k, Proposition 6.12]). -/
theorem connectedSpace (h : AreFourierMukaiPartners f₁ f₂) [ConnectedSpace Y₁] :
    ConnectedSpace Y₂ :=
  h.invariants.1 inferInstance

/-- **Fourier–Mukai partners have the same Krull dimension**, for schemes that are proper over a
field ([Lan26k, Corollary 6.5]). -/
theorem topologicalKrullDim_eq (h : AreFourierMukaiPartners f₁ f₂) :
    topologicalKrullDim Y₁ = topologicalKrullDim Y₂ :=
  h.invariants.2.1

/-- **A Fourier–Mukai partner of an equidimensional Cohen–Macaulay scheme is equidimensional and
Cohen–Macaulay**, for schemes that are proper over a field ([Lan26k, Remark 2.3 and
Proposition 6.15]). -/
theorem isCohenMacaulay_and_equidimensional (h : AreFourierMukaiPartners f₁ f₂)
    (hY : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd : Equidimensional Y₁) :
    AlgebraicGeometry.IsCohenMacaulay Y₂ ∧ Equidimensional Y₂ :=
  h.invariants.2.2 ⟨hY, hd⟩

end DCAG.CompleteIntersection.AreFourierMukaiPartners
