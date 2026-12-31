/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.Perfect.ResolutionPropertyQuasiAffine
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GlobalFunctionsColimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Separated
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AffineOverAffineFpqcDescent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.QuasiFiniteNormalization
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FpqcCovering
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageSpecFactorization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteMorphismSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineCanonicalFactorization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpecGlobalFunctionsTerminalIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.QuasiAffine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.Pushouts.DerivedPushoutEtaleBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.CompactGeneration
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.BoxProduct

/-!
# Box products of compact generators

Guisado Villalgordo–Lank (GL26), §5, **Lemma 5.4** (`lem:neeman2023cor5_10`): for morphisms
`f_i : Y_i ⟶ T` of quasi-compact quasi-separated algebraic spaces and compact generators `P_i`
of `D_qc(Y_i)`, `Lg₁^*P₁ ⊗^L Lg₂^*P₂` lies in `D_qc(Y₁ ×_T Y₂)` and is a compact generator of it.
As GL26 Remark 5.5 says, it is a version of [Nee23, Corollary 5.10] for the small étale site.

## Main results

* `exists_isEtale_isSurjective_isQuasiAffineHom_comp`: for `f : Y ⟶ T` there is an étale surjection
  `s : U ⟶ Y` from an affine scheme such that `f ∘ s` is quasi-affine (steps 1 to 3 below).
* `isZero_of_isZero_push_pullback_snd`: the direct image along a base change of a quasi-affine
  morphism reflects zero objects of `D_qc` (step 4).
* `isCompactGeneratorQc_boxObj`: **Lemma 5.4**, as stated.

## Implementation notes

The proof uses GL26 Lemma 3.2, Stacks 03WN, 03WO, 073B, 082J and AxiomMath's
`isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover` and
`isQuasiAffineHom_of_isQuasiFinite_isSeparated`.

Non-vacuity: every quasi-compact quasi-separated space has a compact generator of `D_qc`
(`exists_isCompactGeneratorQc`).

## References

* [GL26], Lemma 5.4 and Remark 5.5; [Nee23], Corollary 5.10.
* Stacks Project, Tags 03WN, 03WO, 073B, 082J.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.RelativelyQuasiPerfect

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A quasi-compact and quasi-separated algebraic space `T` has an étale surjection `v : V ⟶ T` from
an affine scheme, and `v` is quasi-affine: it is separated, quasi-compact and locally quasi-finite,
so that Zariski's main theorem applies ([Stacks, Tag 082J]). -/
theorem exists_isEtale_isSurjective_isQuasiAffineHom
    (T : AlgebraicSpaces B S hS) (hTqc : IsQuasiCompactSpace B S hS T.1)
    (hTqs : IsQuasiSeparatedSpace T) :
    ∃ (V : BigFppfOver B S hS) (v : Space.representedSpace V ⟶ T),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧ IsEtale B S hS v.hom ∧
        IsSurjective B S hS v.hom ∧ IsQuasiCompact B S hS v.hom ∧
        Space.IsQuasiAffineHom B S hS v.hom := by
  obtain ⟨V, v₀, hVaff, hvs, hvet⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS T.1 T.2).1 hTqc
  let v : Space.representedSpace V ⟶ T := ObjectProperty.homMk v₀
  have hvqc : IsQuasiCompact B S hS v.hom :=
    AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS T.2
      hTqs
      (AlgebraicSpace.nonVacuity_affine_univ V hVaff).1 v.hom
  exact ⟨V, v, hVaff, hvet, (presheafSurjective_iff_isSurjective_yoneda B S hS T.1 T.2 V v₀).1 hvs,
    hvqc,
    isQuasiAffineHom_of_isQuasiFinite_isSeparated (Space.representedSpace V).2 T.2
      ⟨isLocallyQuasiFinite_of_isEtale B S hS T.2 hvet, hvqc⟩
      (isSeparated_of_isEtale_of_isAffine B S hS T.2 V hVaff v₀ hvet)⟩

/-- Let `f : Y ⟶ T` be a morphism of quasi-compact algebraic spaces with `T` quasi-separated.  There
is an étale surjection `s : U ⟶ Y` from an affine scheme such that `f ∘ s` is quasi-affine: with
`v : V ⟶ T` an étale surjection from an affine scheme, `U` is an affine étale cover of `Y ×_T V`,
and `f ∘ s` is the composite of a morphism `U ⟶ V` of affine schemes and of `v`
([Stacks, Tag 03WN]). -/
theorem exists_isEtale_isSurjective_isQuasiAffineHom_comp
    {Y T : AlgebraicSpaces B S hS} (f : Y ⟶ T) (hTqc : IsQuasiCompactSpace B S hS T.1)
    (hTqs : IsQuasiSeparatedSpace T) (hYqc : IsQuasiCompactSpace B S hS Y.1) :
    ∃ (U : BigFppfOver B S hS) (s : Space.representedSpace U ⟶ Y),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧ IsEtale B S hS s.hom ∧
        IsSurjective B S hS s.hom ∧ Space.IsQuasiAffineHom B S hS (s ≫ f).hom := by
  obtain ⟨V, v, hVaff, hvet, hvsurj, hvqc, hvqa⟩ :=
    exists_isEtale_isSurjective_isQuasiAffineHom T hTqc hTqs
  have sqW : IsPullback (pullback.snd f v) (pullback.fst f v) v f :=
    (IsPullback.of_hasPullback f v).flip
  have hWqc : IsQuasiCompactSpace B S hS (pullback f v).1 :=
    AlgebraicGeometry.Space.isQuasiCompactSpace_of_isQuasiCompact B S hS Y.2 hYqc
      (pullback.fst f v).hom
      (isQuasiCompact_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS sqW) hvqc)
  obtain ⟨U, u₀, hUaff, hus, huet⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS (pullback f v).1
      (pullback f v).2).1 hWqc
  let u : Space.representedSpace U ⟶ pullback f v := ObjectProperty.homMk u₀
  have hUV : IsAffineHom B S hS (u ≫ pullback.snd f v).hom :=
    isAffineHom_of_isAffineSpace_source_of_isAffineSpace_target B S hS _
      (isAffineSpace_yoneda B S hS U hUaff) (isAffineSpace_yoneda B S hS V hVaff)
  refine ⟨U, u ≫ pullback.fst f v, hUaff, isEtale_comp B S hS huet
      (isEtale_of_isPullback B S hS (pullback.snd f v) (pullback.fst f v) v f sqW hvet),
    isSurjective_comp B S hS
      ((presheafSurjective_iff_isSurjective_yoneda B S hS (pullback f v).1 (pullback f v).2 U u₀).1
        hus)
      (isSurjective_of_isPullback B S hS sqW hvsurj), ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact AlgebraicGeometry.Space.IsQuasiAffineHom.comp (Space.representedSpace U).2
    (Space.representedSpace V).2 T.2 (isQuasiAffineHom_of_isAffineHom hUV) hvqa

/-- Let `g : U ⟶ T` be quasi-affine, with `U` and `Y` quasi-compact and quasi-separated and `T`
quasi-separated.  The base change `h : U ×_T Y ⟶ Y` of `g` is quasi-affine ([Stacks, Tag 03WO]), so
`Rh_*` reflects zero objects of `D_qc` ([GL26, Lemma 3.2]). -/
theorem isZero_of_isZero_push_pullback_snd
    {U Y T : AlgebraicSpaces B S hS} (g : U ⟶ T) (f : Y ⟶ T)
    (hTqs : IsQuasiSeparatedSpace T)
    (hUqc : IsQuasiCompactSpace B S hS U.1) (hUqs : IsQuasiSeparatedSpace U)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hg : Space.IsQuasiAffineHom B S hS g.hom) (N : D B S hS (pullback g f)) (hN : Dqc _ N)
    (h : IsZero ((push (pullback.snd g f)).obj N)) : IsZero N := by
  have sq := AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback g f)
  have hgqc : IsQuasiCompact B S hS g.hom :=
    AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS T.2
      hTqs hUqc _
  have hgqs : IsQuasiSeparated B S hS g.hom :=
    AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS
      U.2 hUqs _
  exact AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom (pullback.snd g f)
    (AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback sq hg)
    (AlgebraicGeometry.Space.isQuasiCompactSpace_of_isQuasiCompact B S hS Y.2 hYqc _
      (isQuasiCompact_of_isPullback B S hS sq hgqc))
    (isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS (pullback g f).2 hYqs
      (isQuasiSeparated_of_isPullback B S hS sq hgqs)) hYqs N hN h

/-- **Lemma 5.4** (`lem:neeman2023cor5_10`): for morphisms `f_i : Y_i ⟶ T` of quasi-compact
quasi-separated algebraic spaces and compact generators `P_i` of `D_qc(Y_i)`, `Lg₁^*P₁ ⊗^L Lg₂^*P₂`
lies in `D_qc(Y₁ ×_T Y₂)` and is a compact generator of it.

Source statement: Let $f_i\colon Y_i \to S$ be morphisms of quasi-compact quasi-separated algebraic
spaces. If $P_i$ compactly generates $D_{\operatorname{qc}}(Y_i)$ for each $i$, then
$D_{\operatorname{qc}}(Y_1\times_{S} Y_2)$ is compactly generated by $\mathbf{L}g_1^\ast P_1
\otimes^{\mathbf{L}} \mathbf{L}g_2^\ast P_2$ where $g_i\colon Y_1\times_{S} Y_2 \to Y_i$ are the
natural projections. -/
@[paper GL26 "lem:neeman2023cor5_10"]
theorem isCompactGeneratorQc_boxObj
    {T Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ T) (f₂ : Y₂ ⟶ T)
    (hTqc : IsQuasiCompactSpace B S hS T.1) (hTqs : IsQuasiSeparatedSpace T)
    (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1) (hY₁qs : IsQuasiSeparatedSpace Y₁)
    (hY₂qc : IsQuasiCompactSpace B S hS Y₂.1) (hY₂qs : IsQuasiSeparatedSpace Y₂)
    (P₁ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y₁.1 Y₁.2)
    (P₂ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y₂.1 Y₂.2)
    (hP₁ : IsCompactGeneratorQc P₁) (hP₂ : IsCompactGeneratorQc P₂) :
    ∃ hG : Dqc (pullback f₁ f₂) (boxObj f₁ f₂ (qcObj P₁) (qcObj P₂)),
      IsCompactGeneratorQc
        (⟨_, hG⟩ : Space.QuasicoherentDerivedCategory.{u, u} B S hS (pullback f₁ f₂).1
          (pullback f₁ f₂).2) := by
  obtain ⟨U, s, hUaff, hs, hssurj, hqa⟩ :=
    exists_isEtale_isSurjective_isQuasiAffineHom_comp f₁ hTqc hTqs hY₁qc
  obtain ⟨hUqc, hUqs, -, -⟩ := AlgebraicSpace.nonVacuity_affine_univ U hUaff
  exact isCompactGeneratorQc_boxObj_of_conservative
    f₁ f₂ hTqs hY₁qc hY₁qs hY₂qc hY₂qs P₁ P₂ hP₁ hP₂ s hs
    hssurj hUqc hUqs fun N hN h ↦
      isZero_of_isZero_push_pullback_snd (s ≫ f₁) f₂ hTqs hUqc hUqs hY₂qc hY₂qs hqa N hN h

end DCAG.RelativelyQuasiPerfect
