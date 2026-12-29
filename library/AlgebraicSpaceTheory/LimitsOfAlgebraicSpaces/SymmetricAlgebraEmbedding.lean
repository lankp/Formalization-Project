/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.SectionsFilteredColimit
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ProjectiveBundle.Basic
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.QuasiAffineClosedInFinitePresentationQcqs
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FinitePresentationGeneration.Main
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ZariskiMainTheoremQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SymmetricSpecPoints
public import Preliminaries.ModulesOnSites.Sheaf.DirectSumSeparated

/-!
# Quasi-affine morphisms embed into the spectrum of a symmetric algebra

Let `X` be a quasi-compact and quasi-separated algebraic space.  A quasi-affine morphism `Y ⟶ X` of
finite type is an immersion into the spectrum `𝐀(𝒢)` of the symmetric algebra of a quasi-coherent
module `𝒢` of finite presentation, followed by the projection.

## Main results

* `AlgebraicGeometry.Space.isQuasiAffineHom_of_isQuasiAffine_source`: a morphism from a
  quasi-affine scheme to a quasi-compact and quasi-separated algebraic space is quasi-affine.
* `AlgebraicGeometry.Space.symmetricAlgebraBounded_of_isFinitePresentationOnSite`: the projective
  bundle of a module of finite presentation exists on the site.
* `AlgebraicGeometry.Space.exists_hom_symmetricSpec`: the morphism to
  `𝐀(𝒢)` given by a linear map from `𝒢` to the direct image of the structure sheaf.
* `AlgebraicGeometry.Space.exists_isImmersion_symmetricSpec`: the
  embedding.

## References

* [Nee23, proof of Lemma 6.9]
* [Stacks, Tags 02LR, 0418 and 07V9]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Quasi-affine morphisms -/

/-- A morphism from a quasi-affine scheme to a quasi-compact and quasi-separated algebraic space is
quasi-affine. -/
theorem isQuasiAffineHom_of_isQuasiAffine_source
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hqc : IsQuasiCompactSpace B S hS X) (hqs : IsAbsolutelyQuasiSeparated B S hS
      B.contains_terminal X)
    {T : BigFppfOver B S hS} (hT : Scheme.IsQuasiAffine ((BigFppfOver.toScheme B S hS).obj T))
    (α : yoneda.obj T ⟶ X) : IsQuasiAffineHom B S hS α := by
  have hTs := isAlgebraicSpace_yoneda B S hS T
  -- an affine étale chart `w : W ⟶ X` is quasi-finite and separated, hence quasi-affine
  obtain ⟨W, w, hW, hws, hwe⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS _ hX).1 hqc
  have hWs := isAlgebraicSpace_yoneda B S hS W
  have := hW
  have hwqa : IsQuasiAffineHom B S hS w :=
    isQuasiAffineHom_of_isQuasiFinite_isSeparated hWs hX
      ⟨isLocallyQuasiFinite_of_isEtale B S hS hX hwe,
        isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal hX hqs
          (isQuasiCompactSpace_yoneda_of_isAffine B S hS _ hW) w⟩
      (isSeparated_of_scheme_isSeparated B S hS inferInstance w)
  -- `T ×_X W` is quasi-affine over `T`, so it is a quasi-affine scheme
  have hP : IsQuasiAffineHom B S hS (pullback.fst α w) :=
    IsQuasiAffineHom.of_isPullback (IsPullback.of_hasPullback α w).flip hwqa
  obtain ⟨P, e, he⟩ := exists_representing_isQuasiAffineHom_of_pullback_fst hWs hX hP
  let T' := BigFppfOver.toScheme B S hS
  have hPT : Scheme.IsQuasiAffine (T'.obj P) := by
    have : _root_.AlgebraicGeometry.IsQuasiAffineHom (T'.obj T).toSpecΓ :=
      isQuasiAffineHom_of_isQuasiAffine _ hT inferInstance
    exact Scheme.isQuasiAffine_of_isQuasiAffineHom (_ ≫ (T'.obj T).toSpecΓ)
      (MorphismProperty.comp_mem _ _ _ he this) inferInstance
  have key := (isQuasiAffineHom_tfae_of_isAlgebraicSpace hTs hX α).out 3 2
  refine key.1 ⟨W, w, P, e ≪≫ pullbackSymmetry α w, hws,
    (isEtale_iff_presheaf_of_yoneda B S hS w).1 hwe, ?_⟩
  exact isQuasiAffineHom_of_isQuasiAffine _ hPT hW

/-- A quasi-affine morphism is quasi-separated. -/
theorem isQuasiSeparated_of_isQuasiAffineHom {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQuasiAffineHom B S hS f.hom) : IsQuasiSeparated B S hS f.hom := by
  have h := ((isQuasiAffineHom_tfae_of_isAlgebraicSpace Y.2 X.2 f.hom).out 2 1).1 hf
  refine (isQuasiSeparated_iff_presheaf B S hS f.hom Y.2 X.2 h.rep).2
    (MorphismProperty.relative_monotone (MorphismProperty.monotone_inverseImage _
      fun _ _ k hk ↦ ?_) _ h)
  have : _root_.AlgebraicGeometry.IsQuasiAffineHom k := hk
  exact inferInstanceAs (QuasiSeparated k)

/-! ### The size of the symmetric algebra -/

/-- The homogeneous pieces of the symmetric algebra of a quasi-coherent module of finite
presentation have fewer than `B.cutoff` sections over every étale chart, so that the projective
bundle `𝐏(ℰ)` exists on the site. -/
theorem symmetricAlgebraBounded_of_isFinitePresentationOnSite (X : AlgebraicSpaces B S hS)
    (E : SheafOfModules.{u} (structureRingSheaf B S hS X)) (hE : E.IsQuasicoherentOnSite)
    (hfp : SheafOfModules.IsFinitePresentationOnSite E) : SymmetricAlgebraBounded X E := by
  intro n U
  let A := symmetricAlgebra B S hS X E
  -- a homogeneous piece embeds into the whole symmetric algebra
  have hinj : Function.Injective (A.ungradedIncl n (X := U)) := fun a b h ↦
    DirectSum.of_injective n (A.injective_ungradedUnit
      (isLocallyInjective_toTotalSheaf_smallEtale B S hS X A) U h)
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  exact (Cardinal.mk_le_of_injective hinj).trans_lt
    (sectionsBelowCutoff_symmetricAlgebraSheaf B S hS X E hE hfp U.unop)

/-! ### The embedding -/

/-- **The morphism to `𝐀(𝒢)` given by a linear map** `ψ : 𝒢 ⟶ f_*𝒪_Y`, for `f : Y ⟶ X` and a
module `𝒢` of finite presentation: a morphism `g : Y ⟶ 𝐀(𝒢)` over `X` such that every section in
the image of `ψ` is in the image of the homomorphism of algebras of `g`. -/
theorem exists_hom_symmetricSpec {X Y : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (G : Modules.{u, u} B S hS X.1 X.2) (hG : G.IsQuasicoherentOnSite)
    (hfp : SheafOfModules.IsFinitePresentationOnSite G)
    (ψ : G ⟶ AlgebraSheaf.underlyingModule (pushforwardAlgebra B S hS (Over.mk f))) :
    ∃ g : Over.mk f ⟶ (symmetricSpec G hG
        (sectionsBelowCutoff_symmetricAlgebraSheaf B S hS X G hG hfp)).obj,
      ∀ (U : SmallEtale B S hS X.1) {t}, t ∈ Set.range (ψ.val.app (op U)) →
        t ∈ Set.range ((pushforwardAlgebraMap B S hS g).right.hom.app (op U)) := by
  have hA := sectionsBelowCutoff_symmetricAlgebraSheaf B S hS X G hG hfp
  let g := (linearMapEquiv G hG hA f).symm (ψ ≫ (underlyingModulePushforwardAlgebraIso f).hom)
  have hg := linearMapEquiv_apply G hG hA f g
  rw [Equiv.apply_symm_apply] at hg
  refine ⟨g, fun U t ⟨m, hm⟩ ↦ ⟨(pushforwardAlgebraSymmetricSpecIso G hG hA).inv.right.hom.app
    (op U) ((symmetricAlgebraGenHom G).val.app (op U) m), ?_⟩⟩
  exact (congrArg (fun φ ↦ φ.val.app (op U) m) hg).symm.trans hm

/-- **A quasi-affine morphism of finite type is an immersion into the spectrum of a symmetric
algebra** ([Nee23, proof of Lemma 6.9, (i)]): for `f : Y ⟶ X` quasi-affine of finite type, with `X`
quasi-compact and quasi-separated, there are a quasi-coherent module `𝒢` of finite presentation and
an immersion `Y ⟶ 𝐀(𝒢)` over `X`.  The module `𝒢` is a term of a filtered colimit with value
`f_*𝒪_Y`, chosen so that finitely many given sections of `f_*𝒪_Y` over an affine étale chart come
from it (AxiomMath's `exists_isFilteredColimit_isFinitePresentationOnSite`, Stacks 07V9, and
`exists_finset_isImmersion_of_pushforwardRingMap_app`). -/
theorem exists_isImmersion_symmetricSpec
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hfqa : IsQuasiAffineHom B S hS f.hom) (hft : IsFiniteType B S hS f.hom)
    (hqc : IsQuasiCompactSpace B S hS X.1) (hqs : IsAbsolutelyQuasiSeparated B S hS
      B.contains_terminal X.1) :
    ∃ (G : SheafOfModules.{u} (structureRingSheaf B S hS X)) (hG : G.IsQuasicoherentOnSite)
      (hfp : SheafOfModules.IsFinitePresentationOnSite G)
      (g : Over.mk f ⟶ (symmetricSpec G hG
        (sectionsBelowCutoff_symmetricAlgebraSheaf B S hS X G hG hfp)).obj),
      IsImmersion B S hS g.left.hom := by
  obtain ⟨U, hU, s, hs⟩ :=
    exists_finset_isImmersion_of_pushforwardRingMap_app B S hS f hfqa hft.1 hqc
  let F : Modules.{u, u} B S hS X.1 X.2 :=
    AlgebraSheaf.underlyingModule (pushforwardAlgebra B S hS (Over.mk f))
  have hF : F.IsQuasicoherentOnSite :=
    isQuasicoherent_pushforwardAlgebra B S hS (Over.mk f) hft.2
      (isQuasiSeparated_of_isQuasiAffineHom f hfqa)
  -- `f_*𝒪_Y` is the filtered colimit of modules `D.obj i` of finite presentation
  obtain ⟨I, _, _, D, φ, hfp, ⟨hc⟩⟩ :=
    exists_isFilteredColimit_isFinitePresentationOnSite B S hS B.contains_terminal X.2 hqc hqs F hF
  -- the finitely many sections `s` come from one of them
  let s' : Finset (F.val.obj (op U)) := s
  obtain ⟨i, hi⟩ := exists_subset_range_val_app_of_isColimit X U hU hc s'.finite_toSet
  obtain ⟨g, hg⟩ := exists_hom_symmetricSpec f (D.obj i)
    (hfp i).isQuasicoherentOnSite (hfp i) (φ.app i)
  exact ⟨D.obj i, (hfp i).isQuasicoherentOnSite, hfp i, g, hs _ g fun t ht ↦ hg U (hi ht)⟩

end AlgebraicGeometry.Space
