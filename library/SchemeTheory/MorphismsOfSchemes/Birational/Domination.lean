/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import SchemeTheory.ConstructionsOfSchemes.Nagata
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.NormalProperModel.Basic
public import SchemeTheory.MorphismsOfSchemes.Properties.Excellent
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.DenseOpen
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Preliminaries.CommutativeAlgebra.ColimitPresentation.FinitePresentation
import Preliminaries.Tags.StacksAttribute
import SchemeTheory.CohomologyOfSchemes.ProperLimitStage.NoetherianChow
import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk
import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux1
import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux4
import SchemeTheory.ConstructionsOfSchemes.RestrictIso
import SchemeTheory.Divisors.AdmissibleDominating
import SchemeTheory.Divisors.DivisorSum.Basic
import SchemeTheory.Divisors.ReesAlgebra.Proper
import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
import SchemeTheory.LimitsOfSchemes.AffineNoetherianApproximation
import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Isomorphism
import SchemeTheory.LimitsOfSchemes.Descent.Finiteness.ClosedImmersionLimit
import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.MapToFiniteType
import SchemeTheory.LimitsOfSchemes.GenericPoints
import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
import SchemeTheory.LimitsOfSchemes.ProperImageSystemModels
import SchemeTheory.MoreOnFlatness.SubschemeLimitQcqs
import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.NormalFibre
import SchemeTheory.MorphismsOfSchemes.Birational.Stability
import SchemeTheory.MorphismsOfSchemes.Birational.StrictTransform.Basic
import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
import SchemeTheory.MorphismsOfSchemes.Closure.ImageQuasicoherent
import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.FinitePresentationOpenImmersion
import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
import SchemeTheory.MorphismsOfSchemes.NagataNormalization.FiniteType
import SchemeTheory.MorphismsOfSchemes.Normalization.FlatCodimensionZero
import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
import SchemeTheory.MorphismsOfSchemes.Properties.ExcellentCriteria
import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Fibre
import SchemeTheory.MorphismsOfSchemes.RegularCodimensionOne
import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Reduced
import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
import SchemeTheory.PropertiesOfSchemes.SectionExtension.FiniteSet
import SchemeTheory.ResolutionOfSurfaces.QuadraticTransformations.PointBlowupChain
import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
import SchemeTheory.Varieties.NormalizationBaseChange.Basic

/-!
# Domination of two proper birational morphisms by a third

Let `W` be a normal excellent Noetherian scheme.  Any two normal schemes which are proper and
birational over `W` are dominated by a third: the normalization of the closure, in their fibre
product over `W`, of an open subscheme of `W` over which both are isomorphisms.

## Main results

* `AlgebraicGeometry.exists_isNormal_isFinite_isIso_morphismRestrict`: the normalization of the
  closure of a normal open subscheme.
* `AlgebraicGeometry.exists_isNormal_isBirational_comp_eq`: the third normal scheme.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, the proof of Lemma 9.13.

## Tags

birational morphism, normalization, fibre product
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Order

universe u

namespace AlgebraicGeometry

/-- If `h₁` and `h₂` are isomorphisms over the open subscheme `U`, so is the morphism from their
fibre product. -/
private theorem isIso_pullback_morphismRestrict {W Y₁ Y₂ : Scheme.{u}} (h₁ : Y₁ ⟶ W) (h₂ : Y₂ ⟶ W)
    (U : W.Opens) [IsIso (h₁ ∣_ U)] [IsIso (h₂ ∣_ U)] :
    IsIso ((pullback.fst h₁ h₂ ≫ h₁) ∣_ U) := by
  have h := (isPullback_morphismRestrict (pullback.fst h₁ h₂) (h₁ ⁻¹ᵁ U)).flip.paste_horiz
    (IsPullback.of_hasPullback h₁ h₂).flip
  rw [← morphismRestrict_ι] at h
  have h' := IsPullback.of_right' h (isPullback_morphismRestrict h₂ U).flip
  have : IsIso (pullback.fst h₁ h₂ ∣_ (h₁ ⁻¹ᵁ U)) :=
    (MorphismProperty.isomorphisms Scheme).of_isPullback h' (.infer_property _)
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' this inferInstance

/-- Let `h : Y ⟶ W` be birational and let `U` be an open subset of `W` which contains the generic
points and over which `h` and `g ≫ h` are isomorphisms.  Then `g` is an isomorphism over the inverse
image of `U`, and it is birational if the generic points of its source lie over `U`. -/
private theorem isBirational_of_comp {W Y Z : Scheme.{u}} {g : Z ⟶ Y} {h : Y ⟶ W}
    (hh : IsBirational h) {U : W.Opens} (hU : ∀ w ∈ genericPoints W, w ∈ U) [IsIso (h ∣_ U)]
    (hgh : IsIso ((g ≫ h) ∣_ U)) (hZ : ∀ z ∈ genericPoints Z, h (g z) ∈ U) : IsBirational g := by
  rw [morphismRestrict_comp] at hgh
  exact isBirational_of_isIso_morphismRestrict g (h ⁻¹ᵁ U)
    ((isIso_comp_right_iff _ (h ∣_ U)).1 hgh) hZ
    fun y hy ↦ hU _ (hh.bijOn.mapsTo hy)

/-- The normalization of the scheme-theoretic closure of a normal open subscheme `V` of a Noetherian
Nagata scheme `X` is finite over `X`, it is an isomorphism over `V`, and its generic points lie over
`V`. -/
theorem exists_isNormal_isFinite_isIso_morphismRestrict {X : Scheme.{u}} [IsNoetherian X]
    (hX : IsNagataScheme X) (V : X.Opens) [IsNormal V.toScheme] :
    ∃ (Y : Scheme.{u}) (_ : IsNormal Y) (r : Y ⟶ X), IsFinite r ∧ IsIso (r ∣_ V) ∧
      ∀ y ∈ genericPoints Y, r y ∈ V := by
  let i := V.ι.imageι
  have hi : IsIso (i ∣_ V) := DCAG.SchemeTheoreticImage.isIso_imageι_restrict V
  have : IsNormal (i ⁻¹ᵁ V).toScheme := isNormal_of_isOpenImmersion (i ∣_ V)
  have : IsLocallyNoetherian V.ι.image := LocallyOfFiniteType.isLocallyNoetherian i
  let hZ := finite_irreducibleComponents_of_isCompact V.ι.image
  have : IsNoetherian V.ι.image := { toCompactSpace := QuasiCompact.compactSpace_of_compactSpace i }
  have : IsFinite (V.ι.image.normalization hZ) :=
    Scheme.isFinite_normalization (isNagataScheme_of_locallyOfFiniteType i hX) hZ
  refine ⟨_, V.ι.image.isNormal_normalizationScheme hZ, V.ι.image.normalization hZ ≫ i,
    inferInstance, ?_, fun y hy ↦ ?_⟩
  · rw [morphismRestrict_comp]
    exact IsIso.comp_isIso'
      (Scheme.isIso_normalization_restrict_of_isNormal _ hZ _ inferInstance) hi
  · have hd : Dense ((i ⁻¹ᵁ V : V.ι.image.Opens) : Set V.ι.image) :=
      V.ι.toImage.denseRange.mono (by
        rintro _ ⟨x, rfl⟩
        change (V.ι.toImage ≫ i) x ∈ V
        rw [Scheme.Hom.toImage_imageι]
        exact x.2)
    exact genericPoints_mem_of_dense _ hd ⟨_, V.ι.image.normalization_mem_genericPoints hZ hy⟩

/-- **Lemma 9.13** (`lem:vanishing-discrepancies`), the first paragraph of the proof: any two normal
schemes `Y₁` and `Y₂` which are proper and birational over the normal excellent Noetherian scheme
`W` are dominated by a third.

Source statement: "We first show that any two normal schemes proper and birational over $W$ are
dominated by a third." -/
theorem exists_isNormal_isBirational_comp_eq {W Y₁ Y₂ : Scheme.{u}} [IsNoetherian W] [IsNormal W]
    [IsNormal Y₁] [IsNormal Y₂] (hW : IsExcellentScheme W) (h₁ : Y₁ ⟶ W) (h₂ : Y₂ ⟶ W)
    [IsProper h₁] [IsProper h₂] (hh₁ : IsBirational h₁) (hh₂ : IsBirational h₂) :
    ∃ (Y₃ : Scheme.{u}) (_ : IsNoetherian Y₃) (_ : IsNormal Y₃) (g₁ : Y₃ ⟶ Y₁) (g₂ : Y₃ ⟶ Y₂),
      IsProper g₁ ∧ IsProper g₂ ∧ IsBirational g₁ ∧ IsBirational g₂ ∧ g₁ ≫ h₁ = g₂ ≫ h₂ := by
  let U := h₁.isoOpen ⊓ h₂.isoOpen
  have : IsIso (h₁ ∣_ U) :=
    DCAG.RestrictIso.isIso_morphismRestrict_of_le h₁ inf_le_left inferInstance
  have : IsIso (h₂ ∣_ U) :=
    DCAG.RestrictIso.isIso_morphismRestrict_of_le h₂ inf_le_right inferInstance
  have hU : ∀ w ∈ genericPoints W, w ∈ U := fun w hw ↦
    have hw := (mem_genericPoints_iff_coheight_eq_zero.1 hw).trans_le zero_le_one
    ⟨mem_isoOpen_of_coheight_le_one h₁ hh₁ hw, mem_isoOpen_of_coheight_le_one h₂ hh₂ hw⟩
  let π := pullback.fst h₁ h₂ ≫ h₁
  have hπ : IsIso (π ∣_ U) := isIso_pullback_morphismRestrict h₁ h₂ U
  have : IsNoetherian (pullback h₁ h₂) :=
    DCAG.ResolutionOfSurfaces.isNoetherian_of_isProper_over_noetherian π
  have : IsNormal U.toScheme := isNormal_of_isOpenImmersion U.ι
  have : IsNormal (π ⁻¹ᵁ U).toScheme := isNormal_of_isOpenImmersion (π ∣_ U)
  obtain ⟨Y₃, hY₃, r, _, hr, hgen⟩ := exists_isNormal_isFinite_isIso_morphismRestrict
    (isNagataScheme_of_locallyOfFiniteType π hW.isQuasiExcellentScheme.isNagataScheme) (π ⁻¹ᵁ U)
  have hrπ : IsIso ((r ≫ π) ∣_ U) := by
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hr hπ
  have he₁ : r ≫ π = (r ≫ pullback.fst h₁ h₂) ≫ h₁ := (Category.assoc _ _ _).symm
  have he₂ : r ≫ π = (r ≫ pullback.snd h₁ h₂) ≫ h₂ := by
    simp only [π, pullback.condition, Category.assoc]
  refine ⟨Y₃, DCAG.ResolutionOfSurfaces.isNoetherian_of_isProper_over_noetherian (r ≫ π), hY₃,
    r ≫ pullback.fst h₁ h₂, r ≫ pullback.snd h₁ h₂, inferInstance, inferInstance, ?_, ?_,
    he₁.symm.trans he₂⟩
  · exact isBirational_of_comp hh₁ hU (he₁ ▸ hrπ) hgen
  · refine isBirational_of_comp hh₂ hU (he₂ ▸ hrπ) fun y hy ↦ ?_
    rw [← Scheme.Hom.comp_apply, ← he₂]
    exact hgen y hy

end AlgebraicGeometry
