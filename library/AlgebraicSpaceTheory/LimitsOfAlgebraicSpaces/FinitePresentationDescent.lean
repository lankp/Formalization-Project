/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; split into modules; names.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafPresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictedQuotientOpenImmersion
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.LimitPreservingOfFinitePresentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AffineLimitExistence
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Etale
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Monomorphism
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.Presentation
import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic

/-!
# Algebraic spaces of finite presentation over a limit

For a cofiltered system of quasi-compact and quasi-separated algebraic spaces with affine
transition morphisms, the algebraic spaces of finite presentation over the limit are the colimit of
those over the stages.

## Main results

* `AlgebraicGeometry.Space.exists_model_of_finitePresentation`: an algebraic space of finite
  presentation over the limit is the base change of one over a stage.
* `AlgebraicGeometry.Space.exists_morphism_after_baseChange`: a morphism over the limit between base
  changes is defined over a stage.
* `AlgebraicGeometry.Space.eventually_eq_of_baseChange_eq`: two morphisms that agree over the limit
  agree over a stage.

The index of the system has fewer objects and morphisms than the cofinality of the cutoff of the
site; the versions `…_of_siteContainsBaseChangeLimits` ask that the site contain the limits of the
affine base changes of the system.

## References

* [Stacks Project, Tag 07SK](https://stacks.math.columbia.edu/tag/07SK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type u} [Category.{u} I] [IsCofiltered I]
variable (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
variable (hSize : Cardinal.mk I < B.cutoff.ord.cof)
    (hHomSize : ∀ i j : I, Cardinal.mk (i ⟶ j) < B.cutoff.ord.cof)
variable (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (hQc : ∀ i, IsQuasiCompactSpace B S hS (D.obj i))
    (hQs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i))

include hD hAffine hQc hQs in
/-- Let the site contain the limits of the affine base changes of `D`, and let the limit of `D` be
an algebraic space. An algebraic space of finite presentation over the limit is the base change of
one over a stage. -/
theorem exists_model_of_finitePresentation_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D)
    (hDlim : IsAlgebraicSpace B S hS (limit D))
    (Y : Over (limit D))
    (hY : IsAlgebraicSpace B S hS Y.left)
    (hFp : IsFinitePresentation B S hS Y.hom) :
    ∃ (i : I) (Yᵢ : Over (D.obj i)),
      IsAlgebraicSpace B S hS Yᵢ.left ∧
        IsFinitePresentation B S hS Yᵢ.hom ∧
        Nonempty (Y ≅ (Over.pullback (limit.π D i)).obj Yᵢ) := by
  obtain ⟨W, K, w, k₁, k₂, hws, hwe, hK, l, W₀, R₀, ω, ρ, a, b, hW₀, hω, hρ, ha, hb⟩ :=
    exists_atlas_isPullback_stage hD hAffine hQc hQs hconv hDlim hY hFp
  have hk : yoneda.map k₁ ≫ w ≫ Y.hom = yoneda.map k₂ ≫ w ≫ Y.hom := by rw [reassoc_of% hK.w]
  obtain ⟨m, e, G, hG, hG₁, hG₂⟩ :=
    exists_pullback_hom_of_isPullback hD hAffine hQc hQs hconv hDlim hk hω hρ ha hb
  obtain ⟨W₁, β, ω₁, hW₁, hω₁, hWa⟩ := exists_site_isPullback B S hS (hD m) (hD l) (hAffine e) hω
  obtain ⟨R₁, γ, ρ₁, hR₁, hρ₁, -⟩ := exists_site_isPullback B S hS (hD m) (hD l) (hAffine e) hρ
  obtain ⟨s, t, a₁, b₁, hs, ht, h⟩ :=
    exists_isPairBaseChange_of_pullback_hom hk ha hb hG hG₁ hG₂ hW₁ hR₁
  exact exists_model_of_isPairBaseChange hD hAffine hQc hQs hconv hDlim Y hY hws hwe hK
    (hWa hW₀) hω₁ (hs.symm ▸ hρ₁) (hs.trans ht.symm) h

include hD hAffine hQc hQs in
/-- Let the site contain the limits of the affine base changes of `D`, and let the limit of `D` be
an algebraic space. A morphism over the limit between base changes of algebraic spaces of finite
presentation over a stage is the base change of one over a later stage, up to the canonical
isomorphisms. -/
theorem exists_morphism_after_baseChange_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D)
    (hDlim : IsAlgebraicSpace B S hS (limit D))
    (i : I) (Yᵢ Zᵢ : Over (D.obj i))
    (hY : IsAlgebraicSpace B S hS Yᵢ.left)
    (hZ' : IsAlgebraicSpace B S hS Zᵢ.left)
    (hYfp : IsFinitePresentation B S hS Yᵢ.hom)
    (hZfp : IsFinitePresentation B S hS Zᵢ.hom)
    (f : (Over.pullback (limit.π D i)).obj Yᵢ ⟶
      (Over.pullback (limit.π D i)).obj Zᵢ) :
    ∃ (j : I) (e : j ⟶ i)
      (g : (Over.pullback (D.map e)).obj Yᵢ ⟶
        (Over.pullback (D.map e)).obj Zᵢ)
      (α : (Over.pullback (limit.π D j)).obj
          ((Over.pullback (D.map e)).obj Yᵢ) ≅
        (Over.pullback (limit.π D i)).obj Yᵢ)
      (β : (Over.pullback (limit.π D j)).obj
          ((Over.pullback (D.map e)).obj Zᵢ) ≅
        (Over.pullback (limit.π D i)).obj Zᵢ),
      (α.hom.left ≫ pullback.fst Yᵢ.hom (limit.π D i) =
        pullback.fst ((Over.pullback (D.map e)).obj Yᵢ).hom (limit.π D j) ≫
          pullback.fst Yᵢ.hom (D.map e)) ∧
      (β.hom.left ≫ pullback.fst Zᵢ.hom (limit.π D i) =
        pullback.fst ((Over.pullback (D.map e)).obj Zᵢ).hom (limit.π D j) ≫
          pullback.fst Zᵢ.hom (D.map e)) ∧
      α.hom ≫ f = (Over.pullback (limit.π D j)).map g ≫ β.hom := by
  have hw : f.left ≫ pullback.snd Zᵢ.hom (limit.π D i) = pullback.snd Yᵢ.hom (limit.π D i) := f.w
  obtain ⟨j, e, G, hG, hGf⟩ := exists_pullbackToStage_comp_eq hD hAffine hconv hQs hDlim hY
    (isQuasiCompactSpace_of_isFinitePresentation B S hS Yᵢ.hom (hD i) (hQc i) hYfp)
    (isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hY (hQs i) hYfp.2.2) hZ' Yᵢ.hom
    Zᵢ.hom hZfp.1 (f.left ≫ pullback.fst _ _)
    (by rw [Category.assoc, pullback.condition, reassoc_of% hw, pullback.condition])
  let g : (Over.pullback (D.map e)).obj Yᵢ ⟶ (Over.pullback (D.map e)).obj Zᵢ :=
    Over.homMk (pullback.lift G (pullback.snd _ _) (hG.trans pullback.condition))
      (pullback.lift_snd _ _ _)
  have hg : g.left ≫ pullback.fst Zᵢ.hom (D.map e) = G := pullback.lift_fst _ _ _
  let α := iteratedBaseChangeIso (D.map e) (limit.π D j) (limit.π D i) (limit.w D e) Yᵢ
  let β := iteratedBaseChangeIso (D.map e) (limit.π D j) (limit.π D i) (limit.w D e) Zᵢ
  have hα : α.hom.left ≫ pullback.fst Yᵢ.hom (limit.π D i) =
      pullback.fst ((Over.pullback (D.map e)).obj Yᵢ).hom (limit.π D j) ≫
        pullback.fst Yᵢ.hom (D.map e) := iteratedBaseChangeIso_hom_fst _ _ _ _ Yᵢ
  have hβ : β.hom.left ≫ pullback.fst Zᵢ.hom (limit.π D i) =
      pullback.fst ((Over.pullback (D.map e)).obj Zᵢ).hom (limit.π D j) ≫
        pullback.fst Zᵢ.hom (D.map e) := iteratedBaseChangeIso_hom_fst _ _ _ _ Zᵢ
  have hα' : α.hom.left ≫ pullback.snd Yᵢ.hom (limit.π D i) =
      pullback.snd ((Over.pullback (D.map e)).obj Yᵢ).hom (limit.π D j) := α.hom.w
  have hαs : α.hom.left ≫ pullbackToStage Yᵢ.hom e =
      pullback.fst ((Over.pullback (D.map e)).obj Yᵢ).hom (limit.π D j) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackToStage_fst, hα]
    · rw [Category.assoc, pullbackToStage_snd, reassoc_of% hα']
      exact pullback.condition.symm
  refine ⟨j, e, g, α, β, hα, hβ, Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)⟩
  · rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, hβ, ← hGf,
      reassoc_of% hαs, reassoc_of% (isPullback_overPullback_map (limit.π D j) g).w, hg]
  · exact (Over.w (α.hom ≫ f)).trans (Over.w ((Over.pullback (limit.π D j)).map g ≫ β.hom)).symm

include hD hAffine hQc in
/-- Let the site contain the limits of the affine base changes of `D`. Two morphisms between
algebraic spaces of finite presentation over a stage whose base changes to the limit agree have the
same base change to a later stage. -/
theorem eventually_eq_of_baseChange_eq_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D)
    (i : I) (Yᵢ Zᵢ : Over (D.obj i))
    (hY : IsAlgebraicSpace B S hS Yᵢ.left)
    (hZ' : IsAlgebraicSpace B S hS Zᵢ.left)
    (hYfp : IsFinitePresentation B S hS Yᵢ.hom)
    (hZfp : IsFinitePresentation B S hS Zᵢ.hom)
    (f g : Yᵢ ⟶ Zᵢ)
    (hfg : (Over.pullback (limit.π D i)).map f =
      (Over.pullback (limit.π D i)).map g) :
    ∃ (j : I) (e : j ⟶ i),
      (Over.pullback (D.map e)).map f =
        (Over.pullback (D.map e)).map g := by
  obtain ⟨j, e, h⟩ := exists_fst_comp_eq hD hAffine hconv hY
    (isQuasiCompactSpace_of_isFinitePresentation B S hS Yᵢ.hom (hD i) (hQc i) hYfp) hZ' (hD i)
    Yᵢ.hom (𝟙 _) Zᵢ.hom hZfp.1 f.left g.left (by simp) (by simp)
    (by simpa only [(isPullback_overPullback_map (limit.π D i) _).w] using
      congrArg (fun k ↦ k.left ≫ pullback.fst Zᵢ.hom (limit.π D i)) hfg)
  refine ⟨j, e, Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)⟩
  · rw [(isPullback_overPullback_map (D.map e) f).w, (isPullback_overPullback_map (D.map e) g).w, h]
  · exact (Over.w ((Over.pullback (D.map e)).map f)).trans
      (Over.w ((Over.pullback (D.map e)).map g)).symm

include hSize hHomSize hD hAffine hQc hQs

/-- An algebraic space of finite presentation over the limit is the base change of one over a
stage. -/
@[stacks 07SK "essential surjectivity"]
theorem exists_model_of_finitePresentation
    (Y : Over (limit D))
    (hY : IsAlgebraicSpace B S hS Y.left)
    (hFp : IsFinitePresentation B S hS Y.hom) :
    ∃ (i : I) (Yᵢ : Over (D.obj i)),
      IsAlgebraicSpace B S hS Yᵢ.left ∧
        IsFinitePresentation B S hS Yᵢ.hom ∧
        Nonempty (Y ≅ (Over.pullback (limit.π D i)).obj Yᵢ) :=
  exists_model_of_finitePresentation_of_siteContainsBaseChangeLimits B S hS D hD hAffine hQc hQs
    (IsSiteSmall.siteContainsBaseChangeLimits B S hS D (.of_lt_cof hSize hHomSize))
    (isAlgebraicSpace_limit B S hS D hSize hHomSize hD hAffine) Y hY hFp

/-- A morphism over the limit between base changes of algebraic spaces of finite presentation over
a stage is the base change of one over a later stage, up to the canonical isomorphisms. -/
@[stacks 07SK "fullness"]
theorem exists_morphism_after_baseChange
    (i : I) (Yᵢ Zᵢ : Over (D.obj i))
    (hY : IsAlgebraicSpace B S hS Yᵢ.left)
    (hZ' : IsAlgebraicSpace B S hS Zᵢ.left)
    (hYfp : IsFinitePresentation B S hS Yᵢ.hom)
    (hZfp : IsFinitePresentation B S hS Zᵢ.hom)
    (f : (Over.pullback (limit.π D i)).obj Yᵢ ⟶
      (Over.pullback (limit.π D i)).obj Zᵢ) :
    ∃ (j : I) (e : j ⟶ i)
      (g : (Over.pullback (D.map e)).obj Yᵢ ⟶
        (Over.pullback (D.map e)).obj Zᵢ)
      (α : (Over.pullback (limit.π D j)).obj
          ((Over.pullback (D.map e)).obj Yᵢ) ≅
        (Over.pullback (limit.π D i)).obj Yᵢ)
      (β : (Over.pullback (limit.π D j)).obj
          ((Over.pullback (D.map e)).obj Zᵢ) ≅
        (Over.pullback (limit.π D i)).obj Zᵢ),
      (α.hom.left ≫ pullback.fst Yᵢ.hom (limit.π D i) =
        pullback.fst ((Over.pullback (D.map e)).obj Yᵢ).hom (limit.π D j) ≫
          pullback.fst Yᵢ.hom (D.map e)) ∧
      (β.hom.left ≫ pullback.fst Zᵢ.hom (limit.π D i) =
        pullback.fst ((Over.pullback (D.map e)).obj Zᵢ).hom (limit.π D j) ≫
          pullback.fst Zᵢ.hom (D.map e)) ∧
      α.hom ≫ f = (Over.pullback (limit.π D j)).map g ≫ β.hom :=
  exists_morphism_after_baseChange_of_siteContainsBaseChangeLimits B S hS D hD hAffine hQc hQs
    (IsSiteSmall.siteContainsBaseChangeLimits B S hS D (.of_lt_cof hSize hHomSize))
    (isAlgebraicSpace_limit B S hS D hSize hHomSize hD hAffine) i Yᵢ Zᵢ hY hZ' hYfp hZfp f

omit hQs in
/-- Two morphisms between algebraic spaces of finite presentation over a stage whose base changes
to the limit agree have the same base change to a later stage. -/
@[stacks 07SK "faithfulness"]
theorem eventually_eq_of_baseChange_eq
    (i : I) (Yᵢ Zᵢ : Over (D.obj i))
    (hY : IsAlgebraicSpace B S hS Yᵢ.left)
    (hZ' : IsAlgebraicSpace B S hS Zᵢ.left)
    (hYfp : IsFinitePresentation B S hS Yᵢ.hom)
    (hZfp : IsFinitePresentation B S hS Zᵢ.hom)
    (f g : Yᵢ ⟶ Zᵢ)
    (hfg : (Over.pullback (limit.π D i)).map f =
      (Over.pullback (limit.π D i)).map g) :
    ∃ (j : I) (e : j ⟶ i),
      (Over.pullback (D.map e)).map f =
        (Over.pullback (D.map e)).map g :=
  eventually_eq_of_baseChange_eq_of_siteContainsBaseChangeLimits B S hS D hD hAffine hQc
    (IsSiteSmall.siteContainsBaseChangeLimits B S hS D (.of_lt_cof hSize hHomSize)) i Yᵢ Zᵢ hY hZ'
    hYfp hZfp f g hfg

end AlgebraicGeometry.Space
