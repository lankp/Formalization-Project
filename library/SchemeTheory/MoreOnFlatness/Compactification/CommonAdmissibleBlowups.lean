/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Compactification/CommonAdmissibleBlowups.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.FinitePresentation
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.KFlat.Single
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.Divisors.Admissible
public import SchemeTheory.Divisors.AdmissibleCommonRefinement
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.Divisors.Transform.FittingKernel
public import SchemeTheory.Divisors.Transform.TwoTermResolution
public import SchemeTheory.MoreOnFlatness.Blowup.DominatedByBlowup
public import SchemeTheory.MoreOnFlatness.Compactification.StrictTransformOpenSubscheme
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
public import SchemeTheory.MorphismsOfSchemes.AmpleProjectiveImmersion.Basic
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.SectionGraphClosure
public import SchemeTheory.MorphismsOfSchemes.Pullback.StalkCartesian
public import SchemeTheory.Schemes.Glueing.PushoutOverBase

/-!
# Common admissible blowups of two schemes

Let `S` be quasi-compact and quasi-separated and `U ⟶ X₁`, `U ⟶ X₂` open immersions of
schemes separated and of finite type over `S`.

## Main results

* `AlgebraicGeometry.exists_common_isAdmissibleBlowup_isOpenImmersion`: there are `U`-admissible
  blowups of `X₁` and `X₂` that are open subschemes of one scheme separated and of finite type over
  `S`, compatibly with `U`.
* `AlgebraicGeometry.exists_isAdmissibleBlowup_isOpenImmersion_of_isIso`: let `q : Z ⟶ X` be an
  isomorphism over `V`. Some admissible blowup of `Z` is an open subscheme of a `V`-admissible
  blowup of `X`.

## References

* [Stacks Project, Tag 01W6](https://stacks.math.columbia.edu/tag/01W6)
* [Stacks Project, Tag 080L](https://stacks.math.columbia.edu/tag/080L)
* [Stacks Project, Tag 080M](https://stacks.math.columbia.edu/tag/080M)
* [Stacks Project, Tag 080N](https://stacks.math.columbia.edu/tag/080N)
* [Stacks Project, Tag 081S](https://stacks.math.columbia.edu/tag/081S)
* [Stacks Project, Tag 0F3X](https://stacks.math.columbia.edu/tag/0F3X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `g : U ⟶ P` lift the open immersion `u : U ⟶ X` along a separated morphism `p`.  Then `p` is
an isomorphism from the scheme-theoretic image of `g` over the image of `u`. -/
theorem isIso_pullback_snd_imageι_comp {P X U : Scheme.{u}} (p : P ⟶ X) [IsSeparated p]
    [QuasiSeparatedSpace X] (u : U ⟶ X) [IsOpenImmersion u]
    (hU : IsCompact (u.opensRange : Set X)) (g : U ⟶ P) (hg : g ≫ p = u) :
    IsIso (pullback.snd (g.imageι ≫ p) u.opensRange.ι) := by
  have h : IsIso (pullback.snd ((u.isoOpensRange.inv ≫ g).ker.subschemeι ≫ p) u.opensRange.ι) :=
    isIso_pullback_snd_imageι_comp_of_section p u.opensRange
      (hU.isRetrocompact u.opensRange.isOpen) (u.isoOpensRange.inv ≫ g)
      (by rw [Category.assoc, hg, Scheme.Hom.isoOpensRange_inv_comp])
  rwa [Scheme.Hom.ker_comp_of_isIso] at h

/-- Let `q : Z ⟶ X` be separated, of finite type and an isomorphism over the quasi-compact open
`V`.  Then some `q⁻¹ V`-admissible blowup of `Z` is an open subscheme of a `V`-admissible blowup of
`X`. -/
theorem exists_isAdmissibleBlowup_isOpenImmersion_of_isIso {Z X : Scheme.{u}} (q : Z ⟶ X)
    [IsSeparated q] [LocallyOfFiniteType q] [QuasiCompact q] [CompactSpace X]
    [QuasiSeparatedSpace X] (V : X.Opens) (hV : IsCompact (V : Set X)) [IsIso (q ∣_ V)] :
    ∃ (B : Scheme.{u}) (b : B ⟶ X) (O : B.Opens) (t : O.toScheme ⟶ Z),
      DCAG.Blowup.IsAdmissibleBlowup V b ∧ DCAG.Blowup.IsAdmissibleBlowup (q ⁻¹ᵁ V) t ∧
        O.ι ≫ b = t ≫ q := by
  obtain ⟨I, hI, hIV, hb, hk⟩ := exists_isAdmissibleBlowup_isOpenImmersion_strictTransform q V hV
  have : IsOpenImmersion (strictTransformToBlowUp q I) := hk
  refine ⟨_, _, (strictTransformToBlowUp q I).opensRange, _, hb,
    (isAdmissibleBlowup_strictTransformToSource q V I hI hIV).comp_iso
      (strictTransformToBlowUp q I).isoOpensRange.symm, ?_⟩
  rw [← cancel_epi (strictTransformToBlowUp q I).isoOpensRange.hom]
  simp [strictTransformToBlowUp, pullback.condition]

/-- In the situation of `exists_isAdmissibleBlowup_isOpenImmersion_of_isIso`, every admissible
blowup of the open `O` is an open subscheme of a `V`-admissible blowup of `X`. -/
private theorem exists_extension_of_isAdmissibleBlowup {Z X B W : Scheme.{u}} {q : Z ⟶ X}
    [CompactSpace Z] [CompactSpace X] [QuasiSeparatedSpace X] {V : X.Opens}
    (hV : IsCompact (V : Set X)) {b : B ⟶ X} (hb : DCAG.Blowup.IsAdmissibleBlowup V b)
    {O : B.Opens} {t : O.toScheme ⟶ Z} (ht : DCAG.Blowup.IsAdmissibleBlowup (q ⁻¹ᵁ V) t)
    (hO : O.ι ≫ b = t ≫ q) (c : W ⟶ O.toScheme)
    (hc : DCAG.Blowup.IsAdmissibleBlowup (t ⁻¹ᵁ (q ⁻¹ᵁ V)) c) :
    ∃ (Y : Scheme.{u}) (d : Y ⟶ X) (l : W ⟶ Y), DCAG.Blowup.IsAdmissibleBlowup V d ∧
      IsOpenImmersion l ∧ l ≫ d = c ≫ t ≫ q := by
  have : IsProper b := hb.isProper
  have : IsProper t := ht.isProper
  have := QuasiCompact.compactSpace_of_compactSpace b
  have : CompactSpace O.toScheme := QuasiCompact.compactSpace_of_compactSpace t
  have := quasiSeparatedSpace_of_quasiSeparated b
  rw [← Scheme.Hom.comp_preimage, ← hO, Scheme.Hom.comp_preimage] at hc
  obtain ⟨Y, d, hd, l, hl⟩ := DCAG.Blowup.exists_admissibleBlowup_isPullback (b ⁻¹ᵁ V) O
    (QuasiCompact.isCompact_preimage _ V.2 hV) (isCompact_iff_compactSpace.mpr ‹_›) c hc
  exact ⟨Y, d ≫ b, l, hb.comp V b d hd, MorphismProperty.of_isPullback hl inferInstance,
    by rw [← hO, ← Category.assoc, ← hl.w, Category.assoc]⟩

/-- Let `l₁ : W ⟶ Y₁` and `l₂ : W ⟶ Y₂` be open immersions of schemes over `S` such that
`W ⟶ Y₁ ×_S Y₂` is a closed immersion.  If `Y₁` and `Y₂` are quasi-compact, separated and of finite
type over `S`, then so is the scheme obtained by glueing them along `W`. -/
theorem exists_glued_of_isClosedImmersion_lift {S Y₁ Y₂ W : Scheme.{u}} [QuasiSeparatedSpace S]
    [CompactSpace S] (g₁ : Y₁ ⟶ S) (g₂ : Y₂ ⟶ S) [LocallyOfFiniteType g₁] [LocallyOfFiniteType g₂]
    [IsSeparated g₁] [IsSeparated g₂] [CompactSpace Y₁] [CompactSpace Y₂]
    (l₁ : W ⟶ Y₁) (l₂ : W ⟶ Y₂) [IsOpenImmersion l₁] [IsOpenImmersion l₂]
    (h : l₁ ≫ g₁ = l₂ ≫ g₂) (hl : IsClosedImmersion (pullback.lift l₁ l₂ h)) :
    ∃ (X : Scheme.{u}) (j₁ : Y₁ ⟶ X) (j₂ : Y₂ ⟶ X) (g : X ⟶ S),
      IsOpenImmersion j₁ ∧ IsOpenImmersion j₂ ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧
        IsSeparated g ∧ l₁ ≫ j₁ = l₂ ≫ j₂ ∧ j₁ ≫ g = g₁ ∧ j₂ ≫ g = g₂ := by
  have := compactSpace_pushout l₁ l₂
  exact ⟨pushout l₁ l₂, pushout.inl l₁ l₂, pushout.inr l₁ l₂,
    pushout.desc g₁ g₂ h, inferInstance, inferInstance,
    locallyOfFiniteType_pushout_desc h,
    (quasiCompact_iff_compactSpace _).2 inferInstance,
    isSeparated_pushout_desc h hl, pushout.condition,
    pushout.inl_desc _ _ h, pushout.inr_desc _ _ h⟩

/-- The scheme-theoretic image `Z` of `U` in `X₁ ×_S X₂`, with its two projections.  It contains `U`
as an open subscheme, and each projection is an isomorphism over the image of `U`. -/
private theorem exists_graphImage_isIso_pullbackSnd {S U X₁ X₂ : Scheme.{u}} (fU : U ⟶ S)
    (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S) [QuasiCompact fU]
    [QuasiSeparatedSpace X₁] [QuasiSeparatedSpace X₂]
    [IsSeparated f₁] [QuasiCompact f₁] [LocallyOfFiniteType f₁]
    [IsSeparated f₂] [QuasiCompact f₂] [LocallyOfFiniteType f₂]
    (u₁ : U ⟶ X₁) (u₂ : U ⟶ X₂) [IsOpenImmersion u₁] [IsOpenImmersion u₂]
    (hu₁ : u₁ ≫ f₁ = fU) (hu₂ : u₂ ≫ f₂ = fU)
    (hU₁ : IsCompact (u₁.opensRange : Set X₁)) (hU₂ : IsCompact (u₂.opensRange : Set X₂)) :
    ∃ (Z : Scheme.{u}) (s : U ⟶ Z) (q₁ : Z ⟶ X₁) (q₂ : Z ⟶ X₂),
      ∃ (_ : IsOpenImmersion s) (hq : q₁ ≫ f₁ = q₂ ≫ f₂),
        IsClosedImmersion (pullback.lift q₁ q₂ hq) ∧
          s ≫ q₁ = u₁ ∧ s ≫ q₂ = u₂ ∧
            s.opensRange = q₁ ⁻¹ᵁ u₁.opensRange ∧ s.opensRange = q₂ ⁻¹ᵁ u₂.opensRange ∧
              IsIso (q₁ ∣_ u₁.opensRange) ∧ IsIso (q₂ ∣_ u₂.opensRange) ∧
                IsSeparated q₁ ∧ IsSeparated q₂ ∧ QuasiCompact q₁ ∧ QuasiCompact q₂ ∧
                  LocallyOfFiniteType q₁ ∧ LocallyOfFiniteType q₂ := by
  have hgraph : u₁ ≫ f₁ = u₂ ≫ f₂ := by rw [hu₁, hu₂]
  have himm : IsImmersion (pullback.lift u₁ u₂ hgraph) :=
    DCAG.AmpleProjectiveImmersion.isImmersion_lift u₁ u₂ hgraph
  have : QuasiCompact (u₁ ≫ f₁) := hu₁ ▸ ‹QuasiCompact fU›
  have : QuasiCompact u₁ := QuasiCompact.of_comp u₁ f₁
  have hgfst : pullback.lift u₁ u₂ hgraph ≫ pullback.fst f₁ f₂ = u₁ := pullback.lift_fst _ _ _
  have hgsnd : pullback.lift u₁ u₂ hgraph ≫ pullback.snd f₁ f₂ = u₂ := pullback.lift_snd _ _ _
  have hgqc : QuasiCompact (pullback.lift u₁ u₂ hgraph) := by
    have : QuasiCompact (pullback.lift u₁ u₂ hgraph ≫ pullback.fst f₁ f₂) := by rwa [hgfst]
    exact QuasiCompact.of_comp _ (pullback.fst f₁ f₂)
  have h₁ := isIso_pullback_snd_imageι_comp (pullback.fst f₁ f₂) u₁ hU₁ _ hgfst
  have h₂ := isIso_pullback_snd_imageι_comp (pullback.snd f₁ f₂) u₂ hU₂ _ hgsnd
  have hs₁ : (pullback.lift u₁ u₂ hgraph).toImage ≫
      (pullback.lift u₁ u₂ hgraph).imageι ≫ pullback.fst f₁ f₂ = u₁ := by simp
  have hs₂ : (pullback.lift u₁ u₂ hgraph).toImage ≫
      (pullback.lift u₁ u₂ hgraph).imageι ≫ pullback.snd f₁ f₂ = u₂ := by simp
  refine ⟨(pullback.lift u₁ u₂ hgraph).image, (pullback.lift u₁ u₂ hgraph).toImage,
    (pullback.lift u₁ u₂ hgraph).imageι ≫ pullback.fst f₁ f₂,
    (pullback.lift u₁ u₂ hgraph).imageι ≫ pullback.snd f₁ f₂, inferInstance,
    by simp only [Category.assoc, pullback.condition], ?_, hs₁, hs₂,
    opensRange_eq_preimage_of_isIso_pullbackSnd _ _ u₁ hs₁,
    opensRange_eq_preimage_of_isIso_pullbackSnd _ _ u₂ hs₂,
    (isIso_morphismRestrict_iff_isIso_pullback_snd _ _).mpr h₁,
    (isIso_morphismRestrict_iff_isIso_pullback_snd _ _).mpr h₂,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  convert (inferInstance : IsClosedImmersion (pullback.lift u₁ u₂ hgraph).imageι)
  ext <;> simp

/-- Two `V`-admissible blowups of a scheme are dominated by a third one, by admissible blowups. -/
private theorem exists_common_isAdmissibleBlowup_pair {Z T₁ T₂ : Scheme.{u}} (V : Z.Opens)
    (t₁ : T₁ ⟶ Z) (t₂ : T₂ ⟶ Z)
    (h₁ : DCAG.Blowup.IsAdmissibleBlowup V t₁)
    (h₂ : DCAG.Blowup.IsAdmissibleBlowup V t₂) :
    ∃ (W : Scheme.{u}) (c : W ⟶ Z) (c₁ : W ⟶ T₁) (c₂ : W ⟶ T₂),
      DCAG.Blowup.IsAdmissibleBlowup V c ∧ c₁ ≫ t₁ = c ∧ c₂ ≫ t₂ = c ∧
        DCAG.Blowup.IsAdmissibleBlowup (t₁ ⁻¹ᵁ V) c₁ ∧
          DCAG.Blowup.IsAdmissibleBlowup (t₂ ⁻¹ᵁ V) c₂ := by
  obtain ⟨W, d, hd, c, hc, hca⟩ := DCAG.Blowup.exists_admissibleBlowup_dominating V
    (fun b : Bool => cond b T₁ T₂)
    (fun b => match b with | false => t₂ | true => t₁)
    (fun b => match b with | false => h₂ | true => h₁)
  exact ⟨W, d, c true, c false, hd, hc true, hc false, hca true, hca false⟩

/-- Let `q₁ : Z ⟶ X₁` and `q₂ : Z ⟶ X₂` be isomorphisms over the opens `V₁` and `V₂`, with the same
inverse image in `Z`.  Some admissible blowup of `Z` is an open subscheme of admissible blowups of
`X₁` and of `X₂`. -/
private theorem exists_common_extension {Z X₁ X₂ : Scheme.{u}} [CompactSpace Z] [CompactSpace X₁]
    [CompactSpace X₂] [QuasiSeparatedSpace X₁] [QuasiSeparatedSpace X₂] (q₁ : Z ⟶ X₁)
    (q₂ : Z ⟶ X₂) [IsSeparated q₁] [LocallyOfFiniteType q₁] [QuasiCompact q₁] [IsSeparated q₂]
    [LocallyOfFiniteType q₂] [QuasiCompact q₂] {V₁ : X₁.Opens} {V₂ : X₂.Opens}
    (hV₁ : IsCompact (V₁ : Set X₁)) (hV₂ : IsCompact (V₂ : Set X₂)) [IsIso (q₁ ∣_ V₁)]
    [IsIso (q₂ ∣_ V₂)] {V : Z.Opens} (h₁ : V = q₁ ⁻¹ᵁ V₁) (h₂ : V = q₂ ⁻¹ᵁ V₂) :
    ∃ (W Y₁ Y₂ : Scheme.{u}) (c : W ⟶ Z) (d₁ : Y₁ ⟶ X₁) (d₂ : Y₂ ⟶ X₂) (l₁ : W ⟶ Y₁) (l₂ : W ⟶ Y₂),
      DCAG.Blowup.IsAdmissibleBlowup V c ∧ DCAG.Blowup.IsAdmissibleBlowup V₁ d₁ ∧
        DCAG.Blowup.IsAdmissibleBlowup V₂ d₂ ∧ IsOpenImmersion l₁ ∧ IsOpenImmersion l₂ ∧
          l₁ ≫ d₁ = c ≫ q₁ ∧ l₂ ≫ d₂ = c ≫ q₂ := by
  obtain ⟨B₁, b₁, O₁, t₁, hb₁, ht₁, hO₁⟩ :=
    exists_isAdmissibleBlowup_isOpenImmersion_of_isIso q₁ V₁ hV₁
  obtain ⟨B₂, b₂, O₂, t₂, hb₂, ht₂, hO₂⟩ :=
    exists_isAdmissibleBlowup_isOpenImmersion_of_isIso q₂ V₂ hV₂
  obtain ⟨W, c, c₁, c₂, hc, hc₁, hc₂, hca₁, hca₂⟩ :=
    exists_common_isAdmissibleBlowup_pair V t₁ t₂ (h₁ ▸ ht₁) (h₂ ▸ ht₂)
  obtain ⟨Y₁, d₁, l₁, hd₁, hl₁, h₁⟩ :=
    exists_extension_of_isAdmissibleBlowup hV₁ hb₁ ht₁ hO₁ c₁ (h₁ ▸ hca₁)
  obtain ⟨Y₂, d₂, l₂, hd₂, hl₂, h₂⟩ :=
    exists_extension_of_isAdmissibleBlowup hV₂ hb₂ ht₂ hO₂ c₂ (h₂ ▸ hca₂)
  exact ⟨W, Y₁, Y₂, c, d₁, d₂, l₁, l₂, hc, hd₁, hd₂, hl₁, hl₂, by rw [h₁, reassoc_of% hc₁],
    by rw [h₂, reassoc_of% hc₂]⟩

/-- Let `u₁ : U ⟶ X₁` and `u₂ : U ⟶ X₂` be open immersions of schemes separated and of finite type
over a quasi-compact and quasi-separated scheme `S`.  There are `U`-admissible blowups of `X₁` and
`X₂` and a scheme `X`, separated and of finite type over `S`, that contains both as open subschemes,
compatibly with `U`. -/
@[stacks 0F3X]
theorem exists_common_isAdmissibleBlowup_isOpenImmersion {S U X₁ X₂ : Scheme.{u}}
    [CompactSpace S] [QuasiSeparatedSpace S]
    (fU : U ⟶ S) (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S)
    [LocallyOfFiniteType fU] [QuasiCompact fU] [IsSeparated fU]
    [LocallyOfFiniteType f₁] [QuasiCompact f₁] [IsSeparated f₁]
    [LocallyOfFiniteType f₂] [QuasiCompact f₂] [IsSeparated f₂]
    (u₁ : U ⟶ X₁) (u₂ : U ⟶ X₂) [IsOpenImmersion u₁] [IsOpenImmersion u₂]
    (hu₁ : u₁ ≫ f₁ = fU) (hu₂ : u₂ ≫ f₂ = fU) :
    ∃ (X₁' X₂' X : Scheme.{u}) (b₁ : X₁' ⟶ X₁) (b₂ : X₂' ⟶ X₂)
      (j₁ : X₁' ⟶ X) (j₂ : X₂' ⟶ X)
      (v₁ : U ⟶ X₁') (v₂ : U ⟶ X₂') (v : U ⟶ X) (f : X ⟶ S),
      DCAG.Blowup.IsAdmissibleBlowup u₁.opensRange b₁ ∧
        DCAG.Blowup.IsAdmissibleBlowup u₂.opensRange b₂ ∧
          IsOpenImmersion j₁ ∧ IsOpenImmersion j₂ ∧
            LocallyOfFiniteType f ∧ QuasiCompact f ∧ IsSeparated f ∧
              (v₁ ≫ b₁ = u₁) ∧ (v₂ ≫ b₂ = u₂) ∧
                (v₁ ≫ j₁ = v) ∧ (v₂ ≫ j₂ = v) ∧
                  (b₁ ≫ f₁ = j₁ ≫ f) ∧ (b₂ ≫ f₂ = j₂ ≫ f) ∧ (v ≫ f = fU) := by
  have := QuasiCompact.compactSpace_of_compactSpace fU
  have := QuasiCompact.compactSpace_of_compactSpace f₁
  have := QuasiCompact.compactSpace_of_compactSpace f₂
  have := quasiSeparatedSpace_of_quasiSeparated f₁
  have := quasiSeparatedSpace_of_quasiSeparated f₂
  have hU₁ : IsCompact (u₁.opensRange : Set X₁) := isCompact_range u₁.continuous
  have hU₂ : IsCompact (u₂.opensRange : Set X₂) := isCompact_range u₂.continuous
  obtain ⟨Z, s, q₁, q₂, _, hq, _, hs₁, hs₂, hr₁, hr₂, _, _, _, _, _, _, _, _⟩ :=
    exists_graphImage_isIso_pullbackSnd fU f₁ f₂ u₁ u₂ hu₁ hu₂ hU₁ hU₂
  have := QuasiCompact.compactSpace_of_compactSpace q₁
  obtain ⟨W, Y₁, Y₂, c, d₁, d₂, l₁, l₂, hc, hd₁, hd₂, _, _, hl₁, hl₂⟩ :=
    exists_common_extension q₁ q₂ hU₁ hU₂ hr₁ hr₂
  have : IsProper c := hc.isProper
  have : IsProper d₁ := hd₁.isProper
  have : IsProper d₂ := hd₂.isProper
  obtain ⟨hw, hclosed⟩ := isClosedImmersion_lift_of_isProper f₁ f₂ q₁ q₂ hq d₁ d₂ c l₁ l₂ hl₁ hl₂
  obtain ⟨v, hv⟩ := exists_section_of_isAdmissibleBlowup hc s le_rfl
  have := QuasiCompact.compactSpace_of_compactSpace d₁
  have := QuasiCompact.compactSpace_of_compactSpace d₂
  obtain ⟨X, j₁, j₂, f, hj₁', hj₂', hf, hf', hf'', hj, hj₁, hj₂⟩ :=
    exists_glued_of_isClosedImmersion_lift (d₁ ≫ f₁) (d₂ ≫ f₂) l₁ l₂ hw hclosed
  exact ⟨Y₁, Y₂, X, d₁, d₂, j₁, j₂, v ≫ l₁, v ≫ l₂, v ≫ l₁ ≫ j₁, f, hd₁, hd₂, hj₁', hj₂', hf, hf',
    hf'', by rw [Category.assoc, hl₁, reassoc_of% hv, hs₁],
    by rw [Category.assoc, hl₂, reassoc_of% hv, hs₂], Category.assoc _ _ _,
    by rw [Category.assoc, hj], hj₁.symm, hj₂.symm,
    by simp only [Category.assoc, hj₁, reassoc_of% hl₁, reassoc_of% hv, reassoc_of% hs₁, hu₁]⟩

end AlgebraicGeometry
