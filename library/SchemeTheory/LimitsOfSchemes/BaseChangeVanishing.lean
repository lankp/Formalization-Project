/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/BaseChangeVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.LimitsOfSchemes.AffineBaseCohomology

/-!
# Vanishing of higher direct images after base change

Let `f : X ⟶ Y` be a morphism of quasi-compact quasi-separated schemes whose higher direct images of
quasi-coherent modules vanish above a degree `d`. Then so do those of every base change of `f`: part
of [Stacks, Tag 0EX3].

## Main results

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.isZero_rightDerivedPlus_pushforward_baseChange`: the
  statement above.

## References

* [Stacks Project, Tag 0EX3](https://stacks.math.columbia.edu/tag/0EX3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Cohomology.AffineBase

universe u

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

attribute [local instance] HasDerivedCategory.standard

noncomputable section

/-- In a cartesian square over affine bases, the base change `g'` of the affine `g` is affine. -/
private theorem isAffineHom_of_isPullback_of_isAffine
    {X₀ Y₀ X₁ Y₁ : Scheme.{u}} {f : X₀ ⟶ Y₀} {g' : X₁ ⟶ X₀} {f' : X₁ ⟶ Y₁} {g : Y₁ ⟶ Y₀}
    (sq : IsPullback g' f' f g) [IsAffine Y₀] [IsAffine Y₁] : IsAffineHom g' :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) sq.flip
    (isAffineHom_of_isAffine g)

/-- A module over `S` is zero if its restriction of scalars is. -/
private theorem isZero_of_isZero_restrictScalars {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (M : ModuleCat.{u} S) (h : IsZero ((ModuleCat.restrictScalars.{u} φ.hom).obj M)) :
    IsZero M := by
  rw [ModuleCat.isZero_iff_subsingleton] at h ⊢
  assumption

/-- Over an affine base, the cohomology of a quasi-coherent module vanishes in a degree if its
higher direct image does. -/
theorem isZero_cohomology_of_isZero_rightDerivedPlus_pushforward
    {X₀ Y₀ : Scheme.{u}} (g : X₀ ⟶ Y₀) [QuasiCompact g] [QuasiSeparated g] [IsAffine Y₀]
    (i : ℤ) (F : X₀.Modules) [F.IsQuasicoherent]
    (h : IsZero (((Scheme.Modules.pushforward g).rightDerivedPlus i).obj F)) :
    IsZero (((moduleGlobalSections X₀).rightDerivedPlus i).obj F) := by
  refine isZero_of_isZero_restrictScalars g.appTop _ ?_
  exact IsZero.of_iso ((moduleGlobalSections Y₀).map_isZero h)
      ((cohomologyIsoGlobalSectionsRightDerivedPushforward g i).app ⟨F, inferInstance⟩)

/-- The cohomology of a quasi-coherent module vanishes in a degree if that of its direct image along
an affine morphism does. -/
theorem isZero_cohomology_of_isZero_cohomology_pushforward_of_isAffineHom
    {X₁ X₀ : Scheme.{u}} (g' : X₁ ⟶ X₀) [IsAffineHom g']
    (F₁ : X₁.Modules) [F₁.IsQuasicoherent] {i : ℤ} {n : ℕ} (hin : i = (n : ℤ))
    (h : IsZero (((moduleGlobalSections X₀).rightDerivedPlus i).obj
      ((Scheme.Modules.pushforward g').obj F₁))) :
    IsZero (((moduleGlobalSections X₁).rightDerivedPlus i).obj F₁) := by
  rw [DCAG.DerivedIndexing.isZero_rightDerivedPlus_obj_iff _ hin] at h ⊢
  refine isZero_of_isZero_restrictScalars g'.appTop _ ?_
  exact IsZero.of_iso h (DCAG.Cohomology.AffineComparison.cohomologyIsoPushforward g' F₁ n)

/-- For a cartesian square with affine bases, the higher direct image of `F₁` along `f'` vanishes in
a degree if that of the direct image of `F₁` along `g'` does along `f`. -/
theorem isZero_rightDerivedPlus_pushforward_baseChange_of_isAffine
    {X₀ Y₀ X₁ Y₁ : Scheme.{u}} {f : X₀ ⟶ Y₀} {g' : X₁ ⟶ X₀} {f' : X₁ ⟶ Y₁} {g : Y₁ ⟶ Y₀}
    (sq : IsPullback g' f' f g) [IsAffine Y₀] [IsAffine Y₁]
    [QuasiCompact f] [QuasiSeparated f]
    {i : ℤ} {n : ℕ} (hin : i = (n : ℤ)) (F₁ : X₁.Modules) [F₁.IsQuasicoherent]
    (hvan : IsZero (((Scheme.Modules.pushforward f).rightDerivedPlus i).obj
      ((Scheme.Modules.pushforward g').obj F₁))) :
    IsZero (((Scheme.Modules.pushforward f').rightDerivedPlus i).obj F₁) := by
  have hg' := isAffineHom_of_isPullback_of_isAffine sq
  have hqcf' : QuasiCompact f' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact) sq
      (inferInstanceAs (QuasiCompact f))
  have hqsf' : QuasiSeparated f' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiSeparated) sq
      (inferInstanceAs (QuasiSeparated f))
  exact isZero_rightDerivedPlus_pushforward_of_isZero_cohomology f' i F₁
    (isZero_cohomology_of_isZero_cohomology_pushforward_of_isAffineHom g' F₁ hin
      (isZero_cohomology_of_isZero_rightDerivedPlus_pushforward f i _ hvan))

/-- Every point of `Y'` has an affine neighbourhood that `g` maps to an affine open. -/
private theorem exists_isAffineOpen_le_preimage {Y' Y : Scheme.{u}} (g : Y' ⟶ Y) (y' : Y') :
    ∃ (U : Y.Opens) (V : Y'.Opens), IsAffineOpen U ∧ IsAffineOpen V ∧ y' ∈ V ∧ V ≤ g ⁻¹ᵁ U := by
  obtain ⟨U, hU, hgU, -⟩ := exists_isAffineOpen_mem_and_subset (x := g y') (U := ⊤) (by simp)
  obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := y') (U := g ⁻¹ᵁ U) hgU
  exact ⟨U, V, hU, hV, hyV, hVU⟩

/-- The restriction of a cartesian square to an open of the base and an open of the base change. -/
private theorem exists_isPullback_resLE {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g' : X' ⟶ X}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} (h : IsPullback g' f' f g) (U : Y.Opens) (V : Y'.Opens)
    (hV : V ≤ g ⁻¹ᵁ U) :
    ∃ p : (f' ⁻¹ᵁ V).toScheme ⟶ (f ⁻¹ᵁ U).toScheme,
      IsPullback p (f' ∣_ V) (f ∣_ U) (g.resLE U V hV) := by
  have hsub : f' ⁻¹ᵁ V ≤ g' ⁻¹ᵁ (f ⁻¹ᵁ U) :=
    (f'.preimage_mono hV).trans (by simp only [← Scheme.Hom.comp_preimage, h.w, le_refl])
  refine ⟨g'.resLE _ _ hsub, ?_⟩
  simpa only [← Scheme.Hom.resLE_eq_morphismRestrict] using Scheme.Hom.isPullback_resLE h
    (US := U) (UT := V) (UX := f ⁻¹ᵁ U) (UY := f' ⁻¹ᵁ V)
    (hUST := hV) (hUSX := le_rfl) (hUY := (inf_eq_right.mpr hsub).symm)

/-- In a top-degree base-change situation the higher direct images along `f'` of a quasi-coherent
module vanish above the degree `d`. -/
@[stacks 0EX3 "(a)"]
theorem isZero_rightDerivedPlus_pushforward_baseChange
    (S : DCAG.AlgebraicGeometry.TopDegreeBaseChangeSituation.{u})
    (i : ℤ) (hi : (S.d : ℤ) < i) (F' : S.X'.Modules) [F'.IsQuasicoherent] :
    IsZero (((Scheme.Modules.pushforward S.f').rightDerivedPlus i).obj F') := by
  have : CompactSpace S.X := S.isCompact_X
  have : QuasiSeparatedSpace S.X := S.isQuasiSeparated_X
  have : CompactSpace S.Y := S.isCompact_Y
  have : QuasiSeparatedSpace S.Y := S.isQuasiSeparated_Y
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg S.d).trans hi.le)
  choose U V hU hV hyV hVU using exists_isAffineOpen_le_preimage S.g
  refine isZero_of_isZero_restrict_cover V
    (eq_top_iff.mpr fun y _ ↦ Opens.mem_iSup.mpr ⟨y, hyV y⟩) _ fun y' ↦ ?_
  obtain ⟨p, hp⟩ := exists_isPullback_resLE S.isPullback (U y') (V y') (hVU y')
  have : IsAffine (U y' : Scheme) := hU y'
  have : IsAffine (V y' : Scheme) := hV y'
  have := isAffineHom_of_isPullback_of_isAffine hp
  let F := (Scheme.Modules.restrictFunctor (Scheme.Opens.ι (S.f' ⁻¹ᵁ V y'))).obj F'
  exact IsZero.of_iso (isZero_rightDerivedPlus_pushforward_baseChange_of_isAffine hp rfl F
      (vanishes_above_morphismRestrict S (U y') (hU y').isCompact n hi
        ((Scheme.Modules.pushforward p).obj F) inferInstance))
    (SchemeHigherDirectImage.rightDerivedPlusRestrictObjIso S.f' (V y') n F').symm

end

end DCAG.AlgebraicGeometry.TopDegreeBaseChange
