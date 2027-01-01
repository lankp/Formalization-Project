/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/LocalCompleteIntersection/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Serre
public import Preliminaries.MoreOnAlgebra.Homotopy
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.FaithfullyFlatDescent
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.HomologicalAlgebra.Subobject.Basic
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Descent.EtaleLocal.FinitePresentationLocalAtSource
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.DiagonalConormal.AffineDiagonal
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.Schemes.Immersion.ClosedSubspaceScheme
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.Descent.LocalOnTarget.RegularImmersionFpqc
public import SchemeTheory.Divisors.KoszulRegularSmoothCover
public import SchemeTheory.Divisors.Spaces.RegularImmersionComposition
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Defs
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.SmoothQuotient

/-!
# Local complete intersection morphisms of affine schemes

A morphism of affine schemes is a local complete intersection morphism if and only if the
homomorphism of the rings of global sections is a local complete intersection homomorphism.

## Main results

* `AlgebraicGeometry.isLocalCompleteIntersectionMorphism_iff_appTop`: a morphism of affine schemes
  is a local complete intersection morphism if and only if the homomorphism of the rings of global
  sections is a local complete intersection homomorphism ([Stacks, Tag 07DB]).

## References

* [Stacks Project, Lemma 37.62.5 (Tag 07DB)](https://stacks.math.columbia.edu/tag/07DB)
* [Stacks Project, Definition 37.62.2 (Tag 069F)](https://stacks.math.columbia.edu/tag/069F)
* [Stacks Project, Definition 15.34.2 (Tag 07D0)](https://stacks.math.columbia.edu/tag/07D0)
* [Stacks Project, Lemma 31.21.7 (Tag 063G)](https://stacks.math.columbia.edu/tag/063G)
-/

@[expose] public section

open CategoryTheory
open DCAG.AlgebraicGeometry.RegularIdealSheaf

universe u

namespace AlgebraicGeometry

/-! ### The affine chart supplied by the Koszul condition at a point -/

/-- Restricting a morphism of schemes to an open subscheme `U` of its source does not change the map
on sections over an open `W` of `U`. -/
private theorem appLE_opens_ι_comp {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens) (V : S.Opens)
    (W : U.toScheme.Opens) (e : W ≤ (U.ι ≫ f) ⁻¹ᵁ V) (e' : U.ι ''ᵁ W ≤ f ⁻¹ᵁ V) :
    (U.ι ≫ f).appLE V W e = f.appLE V (U.ι ''ᵁ W) e' := by
  rw [← Scheme.Hom.appLE_comp_appLE U.ι f V (U.ι ''ᵁ W) W e' (U.ι.preimage_image_eq W).ge,
    Scheme.Opens.ι_appLE]
  exact f.appLE_map e' _

/-- At a point where a morphism to an affine scheme `S` is Koszul, the sections over an affine open
neighbourhood are the quotient of a smooth algebra over `Γ(S, ⊤)` by an ideal generated by a
Koszul-regular family. -/
private theorem exists_affineOpen_smooth_surjective_of_koszulAt
    {X S : Scheme.{u}} [IsAffine S] {f : X ⟶ S} {x : X} (hx : KoszulAt f x) :
    ∃ V : X.affineOpens, x ∈ V.1 ∧ ∃ (C : CommRingCat.{u}) (a : Γ(S, ⊤) ⟶ C) (φ : C ⟶ Γ(X, V.1))
      (r : ℕ) (fam : Fin r → C), a.hom.Smooth ∧ Function.Surjective φ.hom ∧
        Koszul.IsKoszulRegular fam ∧ RingHom.ker φ.hom = Ideal.span (Set.range fam) ∧
        f.appLE ⊤ V.1 le_top = a ≫ φ := by
  obtain ⟨-, U, hxU, P, i, π, _, hreg, _, hfact⟩ := hx
  obtain ⟨V, hxV, r, fam, hfam, hker, -⟩ :=
    DCAG.AlgebraicGeometry.exists_affine_koszul_kernel i.liftCoborder hreg ⟨x, hxU⟩
  have hW : IsAffineOpen (i.liftCoborder ⁻¹ᵁ V.1) := V.2.preimage i.liftCoborder
  have hO : IsAffineOpen (i.coborderRange.ι ''ᵁ V.1) := V.2.image_of_isOpenImmersion _
  have hWO : i.liftCoborder ⁻¹ᵁ V.1 ≤ i ⁻¹ᵁ (i.coborderRange.ι ''ᵁ V.1) :=
    (i.liftCoborder_preimage V.1).le
  have hφ : i.appLE _ _ hWO = i.liftCoborder.app V.1 := by
    rw [liftCoborder_app, Scheme.Hom.appLE]
    congr 2
  refine ⟨⟨U.ι ''ᵁ (i.liftCoborder ⁻¹ᵁ V.1), hW.image_of_isOpenImmersion U.ι⟩,
    ⟨⟨x, hxU⟩, hxV, rfl⟩, _, π.appLE ⊤ (i.coborderRange.ι ''ᵁ V.1) le_top, i.appLE _ _ hWO, r, fam,
    HasRingHomProperty.appLE (@Smooth) π ‹Smooth π› ⟨⊤, isAffineOpen_top S⟩ ⟨_, hO⟩ le_top, ?_,
    hfam, ?_, ?_⟩
  · rw [hφ]
    exact i.liftCoborder.app_surjective V.1 V.2
  · rw [hφ]
    exact hker
  · have h := appLE_opens_ι_comp f U ⊤ (i.liftCoborder ⁻¹ᵁ V.1) le_top le_top
    simp only [hfact] at h
    exact h.symm.trans (i.appLE_comp_appLE π ⊤ _ _ le_top hWO).symm

/-- At a point where a morphism to an affine scheme is Koszul, every principal open of a suitable
affine open neighbourhood is a local complete intersection over the target. -/
private theorem isLocalCompleteIntersection_appLE_basicOpen_of_koszulAt
    {X S : Scheme.{u}} [IsAffine S] {f : X ⟶ S} {x : X} (hx : KoszulAt f x) :
    ∃ V : X.affineOpens, x ∈ V.1 ∧ ∀ d : Γ(X, V.1),
      RingHom.IsLocalCompleteIntersection (f.appLE ⊤ (X.basicOpen d) le_top).hom := by
  obtain ⟨V, hxV, C, a, φ, r, fam, ha, hφ, hfam, hker, hfac⟩ :=
    exists_affineOpen_smooth_surjective_of_koszulAt hx
  refine ⟨V, hxV, fun d ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hφ d
  have h := RingHom.IsLocalCompleteIntersection.algebraMap_comp_of_smooth_of_ker_eq_span
    (Dd := Γ(X, X.basicOpen (φ.hom c))) ha hφ fam hfam hker c (V.2.isLocalization_basicOpen _)
  rw [← Scheme.Hom.appLE_map f le_top (homOfLE (X.basicOpen_le _)).op, hfac]
  exact h

/-! ### The forward implication -/

/-- For a local complete intersection morphism of affine schemes, every point has a principal open
neighbourhood `D(b)` such that `Γ(X, ⊤)_b` is a local complete intersection over `Γ(S, ⊤)`. -/
private theorem exists_basicOpen_isLocalCompleteIntersection_localizationAway
    {X S : Scheme.{u}} [IsAffine X] [IsAffine S] {f : X ⟶ S} {x : X} (hx : KoszulAt f x) :
    ∃ b : Γ(X, ⊤), x ∈ X.basicOpen b ∧ RingHom.IsLocalCompleteIntersection
      ((algebraMap Γ(X, ⊤) (Localization.Away b)).comp f.appTop.hom) := by
  obtain ⟨V, hxV, H⟩ := isLocalCompleteIntersection_appLE_basicOpen_of_koszulAt hx
  obtain ⟨b, hbV, hxb⟩ :=
    (isAffineOpen_top X).exists_basicOpen_le (V := V.1) ⟨x, hxV⟩ (Set.mem_univ x)
  have hb : X.basicOpen (X.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op b) = X.basicOpen b := by
    rw [Scheme.basicOpen_res]
    exact inf_eq_right.2 hbV
  have h := H (X.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op b)
  rw [hb] at h
  have : IsLocalization.Away b Γ(X, X.basicOpen b) :=
    (isAffineOpen_top X).isLocalization_basicOpen b
  exact ⟨b, hxb, .algebraMap_comp_of_away (T := Γ(X, X.basicOpen b)) f.appTop.hom b h⟩

/-- A local complete intersection morphism of affine schemes induces a local complete intersection
homomorphism on global sections. -/
private theorem isLocalCompleteIntersection_appTop_of_isLocalCompleteIntersectionMorphism
    {X S : Scheme.{u}} [IsAffine X] [IsAffine S] {f : X ⟶ S}
    (hf : IsLocalCompleteIntersectionMorphism f) :
    RingHom.IsLocalCompleteIntersection f.appTop.hom := by
  choose b hxb hb using fun x ↦
    exists_basicOpen_isLocalCompleteIntersection_localizationAway (hf x)
  have hspan : Ideal.span (Set.range b) = ⊤ := by
    rw [← (isAffineOpen_top X).self_le_iSup_basicOpen_iff]
    exact fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨⟨b x, Set.mem_range_self x⟩, hxb x⟩
  obtain ⟨t, htb, ht⟩ := (Ideal.span_eq_top_iff_finite _).1 hspan
  refine RingHom.isLocalCompleteIntersection_of_localization_away f.appTop.hom
    (fun j ↦ (t.equivFin.symm j : Γ(X, ⊤))) ?_ fun j ↦ ?_
  · rw [← ht]
    exact congrArg Ideal.span ((EquivLike.range_comp Subtype.val t.equivFin.symm).trans
      Subtype.range_coe)
  · obtain ⟨x, hx⟩ := htb (t.equivFin.symm j).2
    exact hx ▸ hb x

/-! ### Koszul-regular immersions into affine schemes -/

/-- A closed immersion whose defining ideal sheaf on the target is Koszul-regular is a
Koszul-regular immersion. -/
private theorem isKoszulRegularImmersion_of_isKoszulRegularIdealSheaf
    {Z Y : Scheme.{u}} (j : Z ⟶ Y) [IsClosedImmersion j]
    (hj : IsKoszulRegularIdealSheaf Y.toLocallyRingedSpace.toRingedSpace
      (definingIdealOfHom j)) :
    IsKoszulRegularImmersion j := by
  have hcb : ∀ y : Y, y ∈ j.coborderRange := by
    intro y
    change y ∈ coborder (Set.range j.base)
    rw [j.isClosedEmbedding.isClosed_range.coborder_eq]
    exact Set.mem_univ y
  refine (isKoszulRegularImmersion_iff j _
    (restrictSubmodule_coborderRange_definingIdealOfHom j)).mpr ?_
  refine (isKoszulRegularIdealSheaf_restrictSubmodule_iff j.coborderRange
    (definingIdealOfHom j)).mpr ?_
  intro y _ hy
  obtain ⟨U, hyU, r, fam, hK, hG⟩ := hj y hy
  exact ⟨U, hyU, fun z _ ↦ hcb z, r, fam, hK, hG⟩

/-- A closed immersion into an affine scheme whose kernel on global sections is a Koszul-regular
ideal is a Koszul-regular immersion. -/
private theorem isKoszulRegularImmersion_of_isKoszulRegular_ker
    {Z Y : Scheme.{u}} [IsAffine Y] (j : Z ⟶ Y) [IsClosedImmersion j]
    (hj : Ideal.IsKoszulRegular (RingHom.ker j.appTop.hom)) :
    IsKoszulRegularImmersion j :=
  isKoszulRegularImmersion_of_isKoszulRegularIdealSheaf j
    ((isKoszulRegularIdealSheaf_iff_kerGeneratedBy j).mpr
      (kerGeneratedBy_of_isLocallySpannedBy
        (by intro A B _ _ φ hφ r fam hfam; exact Koszul.IsKoszulRegular.of_flat φ hφ fam hfam) j
        ((Ideal.isKoszulRegular_iff_isLocallySpannedBy _).mp hj)))

/-- The spectrum of a surjection with Koszul-regular kernel is a Koszul-regular immersion. -/
private theorem isKoszulRegularImmersion_specMap {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (hφ : Function.Surjective φ) (hk : Ideal.IsKoszulRegular (RingHom.ker φ.hom)) :
    letI : IsClosedImmersion (Spec.map φ) := IsClosedImmersion.spec_of_surjective φ hφ
    IsKoszulRegularImmersion (Spec.map φ) := by
  have : IsClosedImmersion (Spec.map φ) := IsClosedImmersion.spec_of_surjective φ hφ
  refine isKoszulRegularImmersion_of_isKoszulRegular_ker (Spec.map φ) ?_
  have hker : RingHom.ker (Spec.map φ).appTop.hom
      = (RingHom.ker φ.hom).comap
        ((Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv : Γ(Spec A, ⊤) →+* A) := by
    rw [show ((Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv : Γ(Spec A, ⊤) →+* A)
      = (Scheme.ΓSpecIso A).hom.hom from rfl]
    rw [← RingHom.ker_equiv_comp _ (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv,
      RingEquiv.toRingHom_eq_coe, Iso.commRingCatIsoToRingEquiv_toRingHom,
      ← CommRingCat.hom_comp, Scheme.ΓSpecIso_naturality, CommRingCat.hom_comp,
      RingHom.comap_ker]
  rw [hker]
  exact Ideal.IsKoszulRegular.comap_ringEquiv
    (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv hk

/-! ### The converse implication -/

/-- A local complete intersection homomorphism of the rings of global sections makes a morphism of
affine schemes a local complete intersection morphism. -/
private theorem isLocalCompleteIntersectionMorphism_of_isLocalCompleteIntersection_appTop
    {X S : Scheme.{u}} [IsAffine X] [IsAffine S] {f : X ⟶ S}
    (hf : RingHom.IsLocalCompleteIntersection f.appTop.hom) :
    IsLocalCompleteIntersectionMorphism f := by
  let : Algebra Γ(S, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  obtain ⟨hft, n, p, hp, hkerp⟩ := hf
  -- The presentation gives a closed immersion of `X` into an affine space over `S`.
  let φ : CommRingCat.of (MvPolynomial (Fin n) Γ(S, ⊤)) ⟶ Γ(X, ⊤) := CommRingCat.ofHom p.toRingHom
  let ψ : Γ(S, ⊤) ⟶ CommRingCat.of (MvPolynomial (Fin n) Γ(S, ⊤)) :=
    CommRingCat.ofHom (algebraMap _ _)
  have : IsClosedImmersion (Spec.map φ) := IsClosedImmersion.spec_of_surjective φ hp
  have : Smooth (Spec.map ψ) := (HasRingHomProperty.Spec_iff (P := @Smooth)).2
    (RingHom.smooth_algebraMap.2 ⟨inferInstance, inferInstance⟩)
  have : LocallyOfFiniteType f :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).2 hft
  have hψφ : ψ ≫ φ = f.appTop := CommRingCat.hom_ext (RingHom.ext p.commutes)
  have hfac : (X.isoSpec.hom ≫ Spec.map φ) ≫ Spec.map ψ ≫ S.isoSpec.inv = f := by
    rw [Category.assoc, ← Spec.map_comp_assoc, hψφ, Scheme.isoSpec_hom_naturality_assoc,
      Iso.hom_inv_id, Category.comp_id]
  refine fun x ↦ ⟨finiteTypeAt_of_locallyOfFiniteType f x, ⊤, trivial, _,
    (⊤ : X.Opens).ι ≫ X.isoSpec.hom ≫ Spec.map φ, Spec.map ψ ≫ S.isoSpec.inv, inferInstance, ?_,
    inferInstance, by rw [Category.assoc, hfac]⟩
  exact DCAG.AlgebraicGeometry.isKoszulRegularImmersion_iso_hom_comp (Scheme.topIso X) _
    (DCAG.AlgebraicGeometry.isKoszulRegularImmersion_iso_hom_comp X.isoSpec _
      (isKoszulRegularImmersion_specMap φ hp hkerp))

/-! ### The affine criterion -/

/-- A morphism of affine schemes is a local complete intersection morphism exactly when the induced
homomorphism of the rings of global sections is a local complete intersection homomorphism. -/
@[stacks 07DB]
theorem isLocalCompleteIntersectionMorphism_iff_appTop {X S : Scheme.{u}} [IsAffine X]
    [IsAffine S] (f : X ⟶ S) :
    IsLocalCompleteIntersectionMorphism f ↔ f.appTop.hom.IsLocalCompleteIntersection :=
  ⟨isLocalCompleteIntersection_appTop_of_isLocalCompleteIntersectionMorphism,
    isLocalCompleteIntersectionMorphism_of_isLocalCompleteIntersection_appTop⟩

end AlgebraicGeometry
