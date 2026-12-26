/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Duality.Domination
import FourierMukai.Duality.TorLocus.ProjectiveBundleEmbedding
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.ProjectiveBundleProper
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.ProjectiveOverAffine
import StacksFrontier.AlgebraicGeometry.Spaces.ImmersionDenseOpenInSchemeTheoreticImage
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Immersions
import StacksFrontier.AlgebraicGeometry.Spaces.ProperPermanence
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactOpenSubspace
import StacksFrontier.AlgebraicGeometry.Spaces.SeparationCancellation
import StacksFrontier.AlgebraicGeometry.Spaces.SurfaceTransfer.DominatingNormalizationReduction

/-!
# Two compactifications of a chart of a proper space

Let `g : X ⟶ Z` be a proper morphism of Noetherian algebraic spaces and `α : V ⟶ X` a morphism of
finite type from a quasi-affine scheme.  The chart `V` is open in spaces `X''` proper over `X` and
`X'` proper over `Z`, with a proper morphism `X'' ⟶ X'` which is the identity on `V`; the space `X'`
is closed in a projective bundle over `Z`.

## Main results

* `FourierMukai.Duality.exists_closures`: the closures of a space in two spaces, one
  over the other.
* `FourierMukai.Duality.exists_isProper_fibreProduct`: the fibre product
  `P₁ ×_X (X ×_Z P₂)`.
* `FourierMukai.Duality.exists_compactifications`: the two compactifications.

## References

* [Nee23, proof of Theorem 6.10]
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Duality

universe u

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The closures of `V` in `P` and in `P₀`**, for quasi-compact immersions `m : V ⟶ P` and
`m₀ : V ⟶ P₀` compatible with a morphism `r : P ⟶ P₀`: closed subspaces `X''` of `P` and `X'` of
`P₀` in which `V` is open, and a morphism `X'' ⟶ X'` over `r` which is the identity on `V`. -/
theorem exists_closures {V P P₀ : AlgebraicSpaces B S hS} (m : V ⟶ P) (m₀ : V ⟶ P₀) (r : P ⟶ P₀)
    (hr : m ≫ r = m₀) (hm : IsImmersion B S hS m.hom) (hm₀ : IsImmersion B S hS m₀.hom)
    (hq : IsQuasiCompact B S hS m.hom) (hq₀ : IsQuasiCompact B S hS m₀.hom) :
    ∃ (X'' X' : AlgebraicSpaces B S hS) (i : V ⟶ X'') (c : X'' ⟶ P) (c' : X' ⟶ P₀) (g' : X'' ⟶ X'),
      IsOpenImmersion B S hS i.hom ∧ DenseRange (pointsMap B S hS V.1 i.hom) ∧
      IsClosedImmersion B S hS c.hom ∧
      IsClosedImmersion B S hS c'.hom ∧ IsOpenImmersion B S hS (i ≫ g').hom ∧
      i ≫ c = m ∧ g' ≫ c' = c ≫ r := by
  have hG := isClosedSubspace_schemeTheoreticImageSubfunctor B S hS m.hom P.2
  have hG₀ := isClosedSubspace_schemeTheoreticImageSubfunctor B S hS m₀.hom P₀.2
  have hsq : m.hom ≫ r.hom = 𝟙 V.1 ≫ m₀.hom :=
    (congrArg InducedCategory.Hom.hom hr).trans (Category.id_comp _).symm
  have hι := schemeTheoreticImageMap_ι B S hS P.2 P₀.2 hsq
  have hleft := toSchemeTheoreticImage_comp_schemeTheoreticImageMap B S hS hsq _ hι
  obtain ⟨hopen, -, -, -, hdense⟩ :=
    isOpenImmersion_and_dense_toSchemeTheoreticImage_of_qc_or_reduced B S hS V.2 P.2 _ hm
      (Or.inl hq)
  refine ⟨⟨_, hG.1⟩, ⟨_, hG₀.1⟩, ObjectProperty.homMk (toSchemeTheoreticImage B S hS m.hom),
    ObjectProperty.homMk (schemeTheoreticImageSubfunctor B S hS m.hom).ι,
    ObjectProperty.homMk (schemeTheoreticImageSubfunctor B S hS m₀.hom).ι,
    ObjectProperty.homMk (schemeTheoreticImageMap B S hS P.2 P₀.2 hsq),
    hopen, hdense, hG.2, hG₀.2, ?_, ?_, ?_⟩
  · have h := (isOpenImmersion_and_dense_toSchemeTheoreticImage_of_qc_or_reduced B S hS V.2 P₀.2 _
      hm₀ (Or.inl hq₀)).1
    rwa [← Category.id_comp (toSchemeTheoreticImage B S hS m₀.hom), ← hleft] at h
  · exact ObjectProperty.hom_ext _ (toSchemeTheoreticImage_ι B S hS m.hom)
  · exact ObjectProperty.hom_ext _ hι

/-- **The fibre product of two projective bundles** ([Nee23, proof of Theorem 6.10]): let
`g : X ⟶ Z` be proper, and let `π₁ : P₁ ⟶ X` and `π₂ : P₂ ⟶ Z` be proper and projective over affine
schemes.  The fibre product `R = P₁ ×_X (X ×_Z P₂)` is proper over `P₁` and over `P₂`, and its
projection to `X` is projective over affine schemes. -/
theorem exists_isProper_fibreProduct {X Z P₁ P₂ : AlgebraicSpaces B S hS} (g : X ⟶ Z)
    (hg : IsProper B S hS g.hom) {π₁ : P₁ ⟶ X} (hπ₁ : IsProper B S hS π₁.hom)
    (hA₁ : IsProjectiveOverAffine π₁.hom) {π₂ : P₂ ⟶ Z} (hπ₂ : IsProper B S hS π₂.hom)
    (hA₂ : IsProjectiveOverAffine π₂.hom) :
    ∃ (R : AlgebraicSpaces B S hS) (p : R ⟶ P₁) (r : R ⟶ P₂),
      IsProper B S hS p.hom ∧ IsProper B S hS r.hom ∧ r ≫ π₂ = p ≫ π₁ ≫ g ∧
      IsProjectiveOverAffine (p ≫ π₁).hom ∧
      ∀ {V : AlgebraicSpaces B S hS} (β : V ⟶ P₁) (β' : V ⟶ P₂), β' ≫ π₂ = β ≫ π₁ ≫ g →
        ∃ δ : V ⟶ R, δ ≫ p = β ∧ δ ≫ r = β' := by
  have hbc := isProper_isStableUnderBaseChange B S hS
  have sq := IsPullback.of_hasPullback g π₂
  have sq' := IsPullback.of_hasPullback π₁ (pullback.fst g π₂)
  have hA := hA₁.comp_of_isPullback
    (hA₂.of_isPullback (AlgebraicSpaces.isPullback_hom B S hS sq.flip))
    (AlgebraicSpaces.isPullback_hom B S hS sq'.flip)
  refine ⟨_, pullback.fst π₁ (pullback.fst g π₂),
    pullback.snd π₁ (pullback.fst g π₂) ≫ pullback.snd g π₂,
    hbc.of_isPullback sq'.flip (hbc.of_isPullback sq.flip hπ₂),
    isProper_comp' B S hS _ _ (pullback g π₂).2 P₂.2 (hbc.of_isPullback sq' hπ₁)
      (hbc.of_isPullback sq hg), ?_, hA, fun β β' h ↦ ?_⟩
  · rw [pullback.condition_assoc, Category.assoc, ← pullback.condition]
  · exact ⟨pullback.lift β (pullback.lift (β ≫ π₁) β' (by rw [Category.assoc, h])) (by simp),
      by simp, by simp⟩

/-- **The two compactifications of a chart** ([Nee23, proof of Theorem 6.10]): let `g : X ⟶ Z` be a
proper morphism of Noetherian algebraic spaces and `α : V ⟶ X` a morphism of finite type from a
quasi-affine scheme of the site.  There are algebraic spaces `X''`, proper over `X` by `q'`, and
`X'`, proper over `Z` by `q`, and a proper morphism `g' : X'' ⟶ X'` with `q ∘ g' = g ∘ q'`; and `V`
is open in `X''`, over `X`, and in `X'`, where its inverse image in `X''` is `V`.  Moreover `X'` is
closed in the projective bundle of a module of finite presentation over `Z`, and `q` and `q'` are
projective over affine schemes. -/
theorem exists_compactifications {hZ : B.Contains (⊤_ Scheme.{u})} {X Z : AlgebraicSpaces B S hS}
    (hX : IsNoetherian B S hS hZ X.1) (hN : IsNoetherian B S hS hZ Z.1) (g : X ⟶ Z)
    (hg : IsProper B S hS g.hom) (T : BigFppfOver B S hS)
    [Scheme.IsQuasiAffine ((BigFppfOver.toScheme B S hS).obj T)] (α : representedSpace T ⟶ X)
    (hα : IsFiniteType B S hS α.hom) :
    ∃ (X'' X' : AlgebraicSpaces B S hS) (q' : X'' ⟶ X) (g' : X'' ⟶ X') (q : X' ⟶ Z)
      (i : representedSpace T ⟶ X''),
      IsProper B S hS q'.hom ∧ IsProper B S hS g'.hom ∧ IsProper B S hS q.hom ∧
      g' ≫ q = q' ≫ g ∧ IsOpenImmersion B S hS i.hom ∧ i ≫ q' = α ∧
      IsOpenImmersion B S hS (i ≫ g').hom ∧ IsPullback i (𝟙 _) g' (i ≫ g') ∧
      IsProjectiveOverAffine q'.hom ∧ IsProjectiveOverAffine q.hom ∧
      ∃ (E : SheafOfModules.{u} (structureRingSheaf B S hS Z)) (hE : E.IsQuasicoherentOnSite)
        (_ : SheafOfModules.IsFinitePresentationOnSite E) (hb : SymmetricAlgebraBounded Z E)
        (j : X' ⟶ relativeProjSymmetricAlgebra Z E hE hb),
        IsClosedImmersion B S hS j.hom ∧ j ≫ projectiveBundleπ Z E hE hb = q := by
  obtain ⟨E₁, hE₁, hf₁, hb₁, β, hβ, hβα⟩ :=
    exists_isImmersion_projectiveBundle hZ hX.1 hX.2.1 T α hα
  obtain ⟨E₂, hE₂, hf₂, hb₂, β', hβ', hβα'⟩ := exists_isImmersion_projectiveBundle hZ hN.1 hN.2.1 T
    (α ≫ g) (isFiniteType_comp' B S hS α.hom g.hom X.2 Z.2 hα hg.2.1)
  let P₁ := relativeProjSymmetricAlgebra X E₁ hE₁ hb₁
  let P₂ := relativeProjSymmetricAlgebra Z E₂ hE₂ hb₂
  let π₁ : P₁ ⟶ X := projectiveBundleπ X E₁ hE₁ hb₁
  let π₂ : P₂ ⟶ Z := projectiveBundleπ Z E₂ hE₂ hb₂
  have hπ₁ : IsProper B S hS π₁.hom := isProper_projectiveBundleπ X E₁ hE₁ hb₁ inferInstance
  have hπ₂ : IsProper B S hS π₂.hom := isProper_projectiveBundleπ Z E₂ hE₂ hb₂ inferInstance
  have hA₂ : IsProjectiveOverAffine π₂.hom :=
    isProjectiveOverAffine_projectiveBundleπ Z E₂ hE₂ hb₂ inferInstance
  obtain ⟨R, p, r, hp, hr, hrπ, hA, hR⟩ := exists_isProper_fibreProduct g hg hπ₁
    (isProjectiveOverAffine_projectiveBundleπ X E₁ hE₁ hb₁ inferInstance) hπ₂ hA₂
  obtain ⟨δ, hδp, hδr⟩ := hR β β' (by rw [hβα', reassoc_of% hβα])
  have hP₁ := isNoetherian_of_isProper hZ P₁.2 X.2 hX π₁.hom hπ₁
  have hP₂ := isNoetherian_of_isProper hZ P₂.2 Z.2 hN π₂.hom hπ₂
  have hδ : IsImmersion B S hS δ.hom := isImmersion_of_comp_of_isLocallySeparated B S hS δ.hom p.hom
    (by rw [← hδp] at hβ; exact hβ) (isLocallySeparated_of_isSeparated B S hS hp.1)
  obtain ⟨X'', X', i, c, c', g', hi, hd, hc, hc', hig, hic, hgc⟩ :=
    exists_closures δ β' r hδr hδ hβ' (isQuasiCompact_of_isImmersion_of_isNoetherian B S hS hZ R.2
        (representedSpace T).2 (isNoetherian_of_isProper hZ R.2 P₁.2 hP₁ _ hp) _ hδ)
      (isQuasiCompact_of_isImmersion_of_isNoetherian B S hS hZ P₂.2 (representedSpace T).2 hP₂ _
        hβ')
  have hq' : IsProper B S hS (c ≫ p ≫ π₁).hom := isProper_comp' B S hS _ _ R.2 X.2
    (isProper_of_isClosedImmersion B S hS X''.2 R.2 _ hc)
    (isProper_comp' B S hS _ _ P₁.2 X.2 hp hπ₁)
  have hq : IsProper B S hS (c' ≫ π₂).hom := isProper_comp' B S hS _ _ P₂.2 Z.2
    (isProper_of_isClosedImmersion B S hS X'.2 P₂.2 _ hc') hπ₂
  have hcomm : g' ≫ c' ≫ π₂ = (c ≫ p ≫ π₁) ≫ g := by
    simp only [Category.assoc, reassoc_of% hgc, hrπ]
  have hg' : IsProper B S hS g'.hom := isProper_of_comp_of_isSeparated B S hS X''.2 X'.2 Z.2 _
    (c' ≫ π₂).hom (by
      have h := isProper_comp' B S hS _ g.hom X.2 Z.2 hq' hg
      rwa [show (c ≫ p ≫ π₁).hom ≫ g.hom = g'.hom ≫ (c' ≫ π₂).hom from
        (congrArg InducedCategory.Hom.hom hcomm).symm] at h) hq.1
  exact ⟨X'', X', c ≫ p ≫ π₁, g', c' ≫ π₂, i, hq', hg', hq, hcomm, hi,
    by rw [reassoc_of% hic, reassoc_of% hδp, hβα], hig,
    IsPullback.of_map_of_faithful (F := ObjectProperty.ι _)
      (isPullback_of_isOpenImmersion_of_denseRange (representedSpace T).2 X''.2 X'.2 i.hom g'.hom _
        rfl hi hd hg'.1 hig),
    hA.comp_of_isClosedImmersion hc, hA₂.comp_of_isClosedImmersion hc',
    E₂, hE₂, hf₂, hb₂, c', hc', rfl⟩

end FourierMukai.Duality
