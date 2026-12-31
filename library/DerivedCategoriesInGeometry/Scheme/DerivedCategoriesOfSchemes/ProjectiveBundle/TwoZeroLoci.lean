/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.DivisorOfBidegreeOne
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.IncidenceBundles
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.ProjectiveLineBundleDimension
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.DualizingModuleOverFieldNagata
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.AlgebraicCurves.InseparableGenusChangeCurveDimension
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.RegularSchemes
public import SchemeTheory.PropertiesOfSchemes.Noetherian

/-!
# The equivalence of two zero loci in projective line bundles

Let $\theta \colon F \to E$ be a morphism of modules of rank two on a regular integral scheme $X$ of
finite type over a field, and let $Z_1 \subset \mathbf{P}(F^\vee)$ and $Z_2 \subset \mathbf{P}(E)$
be the zero loci of the sections given by $\theta$. If $Z_1$, $Z_2$ and $Z_1 \times_X Z_2$ have
dimension $\dim X - 1$, then the pullback to $Z_1 \times_X Z_2$ and the direct image give an
equivalence of $D^b_{\mathrm{coh}}(Z_2)$ and $D^b_{\mathrm{coh}}(Z_1)$.

## Main results

* `DCAG.Duality.isEquivalenceOn_pull_push_of_divisorSheaf_iso`: the equivalence for two divisors
  in a hypersurface of class $\mathcal{O}(1, 1)$.
* `DCAG.Duality.isEquivalenceOn_pull_push_of_isZeroLocus`: the equivalence.
* `DCAG.Duality.exists_isDualizing_of_field`: a scheme of finite type over a field has a dualizing
  complex.

## References

* [JL22] Q. Jiang, N. C. Leung, *Derived categories of projectivizations and flops*, Theorem 3.1
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory DCAG.Divisors
open AlgebraicGeometry.Scheme.Modules
open DCAG.AlgebraicGeometry.ReflexiveModules DCAG.RelativeProj DCAG.CategoricalPreliminaries

universe u

namespace DCAG.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

local notation "Lp" => quasiCoherentDerivedPullback'
local notation "Rp" => DerivedPushforward.qcqsRestrictedDerivedPushforward

open TwistedInverseImageDuality in
/-- A scheme of finite type over a field has a dualizing complex. -/
theorem exists_isDualizing_of_field {k : Type u} [Field k] {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    (f : Z ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] : ∃ ω : Std Z, IsDualizing ω :=
  ⟨_, (isDualizingComplex_comparison_iff _).1
    (@isDualizingComplex_of_iso Z _ (Scheme.Modules.hasDerivedCategory Z) _ _
      ((comparison Z).counitIso.app _).symm
      (isDualizingComplex_normalizedDualizingComplex_of_field k f).1)⟩

/-! ### The classes of the divisors -/

section Classes

variable {A B H : Scheme.{u}} (g₁ : H ⟶ A) (g₂ : H ⟶ B) {𝓛₁ G : A.Modules} {𝓛₂ : B.Modules}
  (h₁ : SheafOfModules.IsInvertible A.sheaf.obj A.ringCatSheaf.property 𝓛₁)
  (hG : SheafOfModules.IsInvertible A.sheaf.obj A.ringCatSheaf.property G)
  (h₂ : SheafOfModules.IsInvertible B.sheaf.obj B.ringCatSheaf.property 𝓛₂)
  {δ : H.Modules} (hδ : SheafOfModules.IsInvertible H.sheaf.obj H.ringCatSheaf.property δ)

include h₁ h₂ in
/-- A tensor product of pullbacks of invertible modules, as a complex. -/
theorem nonempty_lineSingle_iso_pullback_tensor
    (e : δ ≅ (Scheme.Modules.pullback g₁).obj 𝓛₁ ⊗ (Scheme.Modules.pullback g₂).obj 𝓛₂) :
    Nonempty (lineSingle δ hδ ≅
      (Lp g₁).obj (lineSingle 𝓛₁ h₁) ⊗ (Lp g₂).obj (lineSingle 𝓛₂ h₂)) := by
  have p₁ := isInvertible_pullback_obj g₁ 𝓛₁ h₁
  have p₂ := isInvertible_pullback_obj g₂ 𝓛₂ h₂
  obtain ⟨a₁⟩ := nonempty_lineSingle_pullback g₁ h₁ p₁ (Iso.refl _)
  obtain ⟨a₂⟩ := nonempty_lineSingle_pullback g₂ h₂ p₂ (Iso.refl _)
  obtain ⟨a⟩ := nonempty_lineSingle_tensor p₁ p₂ hδ e.symm
  exact ⟨a.symm ≪≫ (a₁ ⊗ᵢ a₂).symm⟩

include h₁ hG in
/-- An invertible module $\delta$ with $\delta \otimes g_2^* L_2 \cong g_1^* L_1 \otimes g_1^* G$ is
$g_1^*(L_1 \otimes G) \otimes g_2^* L_2^{-1}$, as a complex. -/
theorem nonempty_lineSingle_iso_pullback_tensor_inv
    (h : SheafOfModules.IsInvertible A.sheaf.obj A.ringCatSheaf.property
      (𝓛₁ ⊗ G : A.Modules))
    (e : δ ⊗ (Scheme.Modules.pullback g₂).obj 𝓛₂ ≅
      (Scheme.Modules.pullback g₁).obj 𝓛₁ ⊗ (Scheme.Modules.pullback g₁).obj G)
    {L₂' : quasiCoherentDerivedCategory B} (e₂ : lineSingle 𝓛₂ h₂ ⊗ L₂' ≅ 𝟙_ _) :
    Nonempty (lineSingle δ hδ ≅ (Lp g₁).obj (lineSingle (𝓛₁ ⊗ G : A.Modules) h) ⊗
      (Lp g₂).obj L₂') := by
  have p₂ := isInvertible_pullback_obj g₂ 𝓛₂ h₂
  have hT := isInvertible_tensor δ ((Scheme.Modules.pullback g₂).obj 𝓛₂)
  obtain ⟨a₂⟩ := nonempty_lineSingle_pullback g₂ h₂ p₂ (Iso.refl _)
  obtain ⟨a⟩ := nonempty_lineSingle_tensor hδ p₂ hT (Iso.refl _)
  obtain ⟨b⟩ := nonempty_lineSingle_iso_pullback_tensor g₁ g₁ h₁ hG hT e
  obtain ⟨c⟩ := nonempty_lineSingle_tensor h₁ hG h (Iso.refl _)
  exact ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ (pullbackInverseIso g₂ e₂).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerLeftIso _ a₂ ≪≫ a ≪≫ b ≪≫ Functor.Monoidal.μIso (Lp g₁) _ _ ≪≫
      (Lp g₁).mapIso c) _⟩

end Classes

/-! ### Two projective line bundles over a scheme of finite type over a field -/

section OverField

variable {X A B P H Z₁ Z₂ D₁ D₂ W : Scheme.{u}} {q₁ : A ⟶ X} {q₂ : B ⟶ X} {pr₁ : P ⟶ A}
  {pr₂ : P ⟶ B} {ι : H ⟶ P} [IsClosedImmersion ι] [IsEffectiveCartierDivisor ι.ker]
  {i₁ : Z₁ ⟶ A} [IsClosedImmersion i₁] {j₁ : D₁ ⟶ H} [IsClosedImmersion j₁] {p₁ : D₁ ⟶ Z₁}
  [IsEffectiveCartierDivisor j₁.ker]
  {i₂ : Z₂ ⟶ B} [IsClosedImmersion i₂] {j₂ : D₂ ⟶ H} [IsClosedImmersion j₂] {p₂ : D₂ ⟶ Z₂}
  [IsEffectiveCartierDivisor j₂.ker] {a₁ : W ⟶ D₁} {a₂ : W ⟶ D₂}

/-- A projective line bundle over a Noetherian scheme is proper, smooth and Noetherian. -/
private lemma IsProjectiveLineBundle.isProper_and_smooth_and_isNoetherian {A X : Scheme.{u}}
    [IsNoetherian X] {q : A ⟶ X} {L : A.Modules} (h : IsProjectiveLineBundle q L) :
    IsProper q ∧ Smooth q ∧ IsNoetherian A :=
  have := h.isProper
  ⟨h.isProper, h.smooth, { LocallyOfFiniteType.isLocallyNoetherian q with
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace q }⟩

/-- Let $A$ and $B$ be projective line bundles over a regular scheme of finite type over a field, $H
\subset A \times_X B$ a divisor of class $\mathcal{O}(1, 1)$, and $D_i \subset H$ the inverse image
of $Z_i$, a divisor. Suppose that $D_1 + \mathcal{O}(0, 1)$ is $\mathcal{O}(1, 0)$ up to a twist
from $A$, that $D_2$ satisfies the symmetric condition, that $D_1$ and $D_2$ are Tor-independent,
and that $H$ is $A$ outside $Z_1$ and $B$ outside $Z_2$. Then the pullback to $D_1 \cap D_2$ and the
direct image give an equivalence of $D^b_{\mathrm{coh}}(Z_2)$ and $D^b_{\mathrm{coh}}(Z_1)$. -/
theorem isEquivalenceOn_pull_push_of_divisorSheaf_iso {k : Type u} [Field k] [IsNoetherian X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (hX : IsRegular X) [IsNoetherian Z₁]
    [IsNoetherian Z₂] (sq : IsPullback pr₁ pr₂ q₁ q₂)
    {𝓛₁ G₁ : A.Modules} (h₁ : IsProjectiveLineBundle q₁ 𝓛₁)
    {𝓛₂ G₂ : B.Modules} (h₂ : IsProjectiveLineBundle q₂ 𝓛₂)
    (hG₁ : SheafOfModules.IsInvertible A.sheaf.obj A.ringCatSheaf.property G₁)
    (hG₂ : SheafOfModules.IsInvertible B.sheaf.obj B.ringCatSheaf.property G₂)
    (sq₁ : IsPullback (j₁ ≫ ι) p₁ pr₁ i₁) (sq₂ : IsPullback (j₂ ≫ ι) p₂ pr₂ i₂)
    (k₀ : divisorSheaf ι.ker ≅
      (Scheme.Modules.pullback pr₁).obj 𝓛₁ ⊗ (Scheme.Modules.pullback pr₂).obj 𝓛₂)
    (m₁ : divisorSheaf j₁.ker ⊗ (Scheme.Modules.pullback (ι ≫ pr₂)).obj 𝓛₂ ≅
      (Scheme.Modules.pullback (ι ≫ pr₁)).obj 𝓛₁ ⊗ (Scheme.Modules.pullback (ι ≫ pr₁)).obj G₁)
    (m₂ : divisorSheaf j₂.ker ⊗ (Scheme.Modules.pullback (ι ≫ pr₁)).obj 𝓛₁ ≅
      (Scheme.Modules.pullback (ι ≫ pr₂)).obj 𝓛₂ ⊗ (Scheme.Modules.pullback (ι ≫ pr₂)).obj G₂)
    {U₁ : A.Opens} (hU₁ : (Set.range i₁)ᶜ ⊆ U₁) [IsIso ((ι ≫ pr₁) ∣_ U₁)]
    {U₂ : B.Opens} (hU₂ : (Set.range i₂)ᶜ ⊆ U₂) [IsIso ((ι ≫ pr₂) ∣_ U₂)]
    (sqW : IsPullback a₁ a₂ j₁ j₂) (hW : TorIndependent j₂ j₁)
    [IsProper (a₁ ≫ p₁)] :
    IsEquivalenceOn (boundedCoherent Z₂) (boundedCoherent Z₁)
      (Lp (a₂ ≫ p₂) ⋙ Rp (a₁ ≫ p₁)) := by
  have h₂' := h₂.of_isPullback sq.flip
  have h₁' := h₁.of_isPullback sq
  have hD₁ := h₂'.of_isPullback sq₁
  have hD₂ := h₁'.of_isPullback sq₂
  obtain ⟨_, _, _⟩ := h₁.isProper_and_smooth_and_isNoetherian
  obtain ⟨_, _, _⟩ := h₂.isProper_and_smooth_and_isNoetherian
  obtain ⟨_, _, _⟩ := h₁'.isProper_and_smooth_and_isNoetherian
  obtain ⟨_, _, _⟩ := h₂'.isProper_and_smooth_and_isNoetherian
  obtain ⟨_, _, _⟩ := hD₁.isProper_and_smooth_and_isNoetherian
  obtain ⟨_, _, _⟩ := hD₂.isProper_and_smooth_and_isNoetherian
  have : IsClosedImmersion a₁ := MorphismProperty.of_isPullback sqW.flip inferInstance
  have : IsClosedImmersion a₂ := MorphismProperty.of_isPullback sqW inferInstance
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k (ι ≫ pr₁ ≫ q₁ ≫ f)
  have : JacobsonSpace H := LocallyOfFiniteType.jacobsonSpace (ι ≫ pr₁ ≫ q₁ ≫ f)
  have := h₁.isInvertible
  have := h₂.isInvertible
  obtain ⟨n₁⟩ := nonempty_dual_lineSingle_tensor _ h₁.isInvertible
  obtain ⟨n₂⟩ := nonempty_dual_lineSingle_tensor _ h₂.isInvertible
  obtain ⟨k'⟩ := nonempty_lineSingle_iso_pullback_tensor pr₁ pr₂ h₁.isInvertible h₂.isInvertible
    (isInvertible_divisorSheaf ι.ker) k₀
  obtain ⟨m₁'⟩ := nonempty_lineSingle_iso_pullback_tensor_inv (ι ≫ pr₁) (ι ≫ pr₂) h₁.isInvertible
    hG₁ h₂.isInvertible (isInvertible_divisorSheaf j₁.ker) (isInvertible_tensor _ _) m₁
    (β_ _ _ ≪≫ n₂)
  obtain ⟨m₂'⟩ := nonempty_lineSingle_iso_pullback_tensor_inv (ι ≫ pr₂) (ι ≫ pr₁) h₂.isInvertible
    hG₂ h₁.isInvertible (isInvertible_divisorSheaf j₂.ker) (isInvertible_tensor _ _) m₂
    (β_ _ _ ≪≫ n₁)
  obtain ⟨ω, hω⟩ := exists_isDualizing_of_field (ι ≫ pr₁ ≫ q₁ ≫ f)
  exact isEquivalenceOn_pull_push_of_two sq h₁ h₂ k' sq₁ sq₂ (β_ _ _ ≪≫ n₁) (β_ _ _ ≪≫ n₂)
    _ m₁' _ m₂' hU₁ hU₂ hω (isRegular_of_smooth q₁ inferInstance hX)
    (isRegular_of_smooth q₂ inferInstance hX) sqW hW

end OverField

/-! ### The equivalence -/

section Main

variable {X Z₁ Z₂ W : Scheme.{u}} {F E : X.Modules} [E.IsQuasicoherent]
  [(dualSheaf F).IsQuasicoherent] {θ : F ⟶ E}
  (hF : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} F 2)
  (hE : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E 2)
  {i₁ : Z₁ ⟶ projectiveBundle X (dualSheaf F)} {i₂ : Z₂ ⟶ projectiveBundle X E}
  [IsClosedImmersion i₁] [IsClosedImmersion i₂]
  (z₁ : IsZeroLocus ((Scheme.Modules.pullback (projectiveBundleToBase X (dualSheaf F))).map
    (dualMap θ) ≫ tautologicalDatumUniv (dualSheaf F)) i₁)
  (z₂ : IsZeroLocus ((Scheme.Modules.pullback (projectiveBundleToBase X E)).map θ ≫
    tautologicalDatumUniv E) i₂)

include hF hE z₁ z₂ in
/-- **The equivalence of two zero loci** ([JL22, Theorem 3.1]). -/
theorem isEquivalenceOn_pull_push_of_isZeroLocus {k : Type u} [Field k]
    [IsNoetherian X] [IsIntegral X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (hX : IsRegular X) [IsNoetherian Z₁] [IsNoetherian Z₂] {p₁ : W ⟶ Z₁} {p₂ : W ⟶ Z₂}
    (sqW : IsPullback p₁ p₂ (i₁ ≫ projectiveBundleToBase X (dualSheaf F))
      (i₂ ≫ projectiveBundleToBase X E)) [IsProper p₁]
    (d₁ : topologicalKrullDim Z₁ + 1 = topologicalKrullDim X)
    (d₂ : topologicalKrullDim Z₂ + 1 = topologicalKrullDim X)
    (d : topologicalKrullDim W + 1 = topologicalKrullDim X) :
    IsEquivalenceOn (boundedCoherent Z₂) (boundedCoherent Z₁) (Lp p₂ ⋙ Rp p₁) := by
  have hF' := isFiniteLocallyFreeOfRank_dualSheaf F 2 hF
  have h₁ := isProjectiveLineBundle_projectiveBundle (dualSheaf F) hF'
  have h₂ := isProjectiveLineBundle_projectiveBundle E hE
  let q₁ := projectiveBundleToBase X (dualSheaf F)
  let q₂ := projectiveBundleToBase X E
  let pr₁ := pullback.fst q₁ q₂
  let pr₂ := pullback.snd q₁ q₂
  have sq : IsPullback pr₁ pr₂ q₁ q₂ := .of_hasPullback _ _
  have sq₁ : IsPullback (pullback.fst pr₁ i₁) (pullback.snd pr₁ i₁) pr₁ i₁ := .of_hasPullback _ _
  have sq₂ : IsPullback (pullback.fst pr₂ i₂) (pullback.snd pr₂ i₂) pr₂ i₂ := .of_hasPullback _ _
  obtain ⟨a₁, a₂, sqD, rfl, rfl⟩ := exists_isPullback_inverseImages sq sq₁ sq₂ sqW
  obtain ⟨H, ι, _, j₁, j₂, _, _, _, _, _, hj₁, hj₂, sqD', hT, hU₁, hU₂, ⟨k₀⟩, ⟨m₁⟩, ⟨m₂⟩⟩ :=
    exists_incidenceHypersurface_projectiveBundle hF hE z₁ z₂ sq f hX d₁ d₂ d sq₁ sq₂ sqD
  rw [← hj₁] at sq₁
  rw [← hj₂] at sq₂
  have hdet₁ := isInvertible_exteriorPower_two _
    ((Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).2
      (isFiniteLocallyFreeOfRank_pullback_obj q₁ E 2 hE))
  have hdet₂ := isInvertible_exteriorPower_two _
    ((Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).2
      (isFiniteLocallyFreeOfRank_pullback_obj q₂ _ 2 hF'))
  let U₁ : (projectiveBundle X (dualSheaf F)).Opens :=
    ⟨(Set.range i₁)ᶜ, i₁.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let U₂ : (projectiveBundle X E).Opens :=
    ⟨(Set.range i₂)ᶜ, i₂.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have := hU₁ U₁ disjoint_compl_left
  have := hU₂ U₂ disjoint_compl_left
  exact isEquivalenceOn_pull_push_of_divisorSheaf_iso f hX sq h₁ h₂ hdet₁ hdet₂ sq₁ sq₂ k₀ m₁ m₂
    (U₁ := U₁) subset_rfl (U₂ := U₂) subset_rfl sqD' hT

end Main

end DCAG.Duality
