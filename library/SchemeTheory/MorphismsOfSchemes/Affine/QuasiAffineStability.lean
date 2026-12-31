/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Affine/QuasiAffineStability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Constructors
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffine
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quasi-affine morphisms: locality on the target, composition and base change

Over an affine target a morphism is quasi-affine exactly when its source is a quasi-affine scheme,
and being quasi-affine is Zariski local on the target.

## Main results

* `AlgebraicGeometry.hasAffineProperty_isQuasiAffineHom`: being quasi-affine is the affine-local
  property that the source is a quasi-affine scheme.
* `AlgebraicGeometry.isQuasiAffineHom_iff_isQuasiAffine`: a morphism to an affine scheme is
  quasi-affine if and only if its source is.
* `AlgebraicGeometry.isQuasiAffineHom_iff_of_iSup_eq_top`: it suffices to test the members of one
  affine open covering of the target.
* `AlgebraicGeometry.Scheme.IsQuasiAffine.of_isQuasiAffineHom`: the source of a quasi-affine
  morphism to a quasi-affine scheme is quasi-affine.
* `AlgebraicGeometry.isQuasiAffineHom_isStableUnderComposition`,
  `AlgebraicGeometry.isQuasiAffineHom_isStableUnderBaseChange`: quasi-affine morphisms are stable
  under composition and base change.

## References

* [Stacks Project, Tag 01SM](https://stacks.math.columbia.edu/tag/01SM)
* [Stacks Project, Tag 01SN](https://stacks.math.columbia.edu/tag/01SN)
* [Stacks Project, Tag 01SO](https://stacks.math.columbia.edu/tag/01SO)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The basic open subscheme defined by a global section of a quasi-affine scheme is
quasi-affine. -/
lemma Scheme.isQuasiAffine_basicOpen (X : Scheme.{u}) [X.IsQuasiAffine] (r : Γ(X, ⊤)) :
    (X.basicOpen r).toScheme.IsQuasiAffine := by
  have hc : IsCompact (X.basicOpen r : Set X) := by
    simpa using isRetrocompact_basicOpen (X := X) r isCompact_univ isOpen_univ
  have : CompactSpace (X.basicOpen r).toScheme := isCompact_iff_compactSpace.mp hc
  exact Scheme.IsQuasiAffine.of_isImmersion (X.basicOpen r).ι

/-- A quasi-compact scheme each of whose points lies in a quasi-affine basic open subscheme
defined by a global section is quasi-affine. -/
lemma Scheme.IsQuasiAffine.of_forall_exists_isQuasiAffine_basicOpen (X : Scheme.{u})
    [CompactSpace X]
    (H : ∀ x : X, ∃ r : Γ(X, ⊤), (X.basicOpen r).toScheme.IsQuasiAffine ∧ x ∈ X.basicOpen r) :
    X.IsQuasiAffine := by
  choose r hr hxr using H
  have hcov : ⨆ x, X.basicOpen (r x) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxr x⟩
  have hqs : QuasiSeparatedSpace X := by
    refine QuasiSeparatedSpace.of_isOpenCover (U := (X.basicOpen <| r ·)) hcov
      (fun _ ↦ isRetrocompact_basicOpen _) (fun x ↦ ?_)
    have := hr x
    exact (isQuasiSeparated_iff_quasiSeparatedSpace _ (X.basicOpen (r x)).2).mpr
      (inferInstanceAs (QuasiSeparatedSpace (X.basicOpen (r x)).toScheme))
  suffices IsOpenImmersion X.toSpecΓ by constructor
  refine IsZariskiLocalAtTarget.of_forall_source_exists_preimage _ fun x ↦ ?_
  refine ⟨PrimeSpectrum.basicOpen (r x),
    (Scheme.toSpecΓ_preimage_basicOpen X (r x)).ge (hxr x), ?_⟩
  suffices IsOpenImmersion ((X.basicOpen (r x)).ι ≫ X.toSpecΓ) by
    convert! this <;> rw [Scheme.toSpecΓ_preimage_basicOpen]
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top]
  have := isLocalization_basicOpen_of_qcqs (X := X) isCompact_univ isQuasiSeparated_univ (r x)
  have := hr x
  refine MorphismProperty.comp_mem _ _ _ ?_ (.of_isLocalization (r x))
  change IsOpenImmersion ((X.basicOpen (r x)).toScheme.toSpecΓ ≫
    Spec.map (X.basicOpen (r x)).topIso.inv)
  infer_instance

/-- A scheme covered by the quasi-affine basic open subschemes of a family of global sections
spanning the unit ideal is quasi-affine. -/
lemma Scheme.IsQuasiAffine.of_span_eq_top (X : Scheme.{u}) (s : Set Γ(X, ⊤))
    (hs : Ideal.span s = ⊤) (hs₂ : ∀ i ∈ s, (X.basicOpen i).toScheme.IsQuasiAffine) :
    X.IsQuasiAffine := by
  have : CompactSpace X := by
    obtain ⟨s', hs', e⟩ := (Ideal.span_eq_top_iff_finite _).mp hs
    rw [← isCompact_univ_iff, ← Opens.coe_top, ← iSup_basicOpen_of_span_eq_top _ _ e]
    simp only [Finset.mem_coe, Opens.iSup_mk, Opens.carrier_eq_coe, Opens.coe_mk]
    apply s'.isCompact_biUnion
    exact fun i hi ↦ isCompact_iff_compactSpace.mpr (hs₂ _ (hs' hi)).toCompactSpace
  refine Scheme.IsQuasiAffine.of_forall_exists_isQuasiAffine_basicOpen X fun x ↦ ?_
  have hx : x ∈ (⨆ i ∈ s, X.basicOpen i) := by
    rw [iSup_basicOpen_of_span_eq_top (⊤ : X.Opens) s hs]; trivial
  simp only [Opens.mem_iSup] at hx
  obtain ⟨i, hi, hxi⟩ := hx
  exact ⟨i, hs₂ i hi, hxi⟩

/-- Quasi-affineness of a morphism of schemes is the affine-local property that the source is a
quasi-affine scheme. -/
@[ega "II 5.1.1"]
instance hasAffineProperty_isQuasiAffineHom :
    HasAffineProperty @IsQuasiAffineHom fun X _ _ _ ↦ X.IsQuasiAffine where
  isLocal_affineProperty := by
    constructor
    · apply AffineTargetMorphismProperty.respectsIso_mk
      · rintro X Y Z e _ _ H
        have : Y.IsQuasiAffine := H
        exact Scheme.IsQuasiAffine.of_isAffineHom e.hom
      · exact fun _ _ _ ↦ id
    · intro X Y _ f r H
      have : X.IsQuasiAffine := H
      change Scheme.IsQuasiAffine _
      rw [Scheme.preimage_basicOpen_top]
      exact X.isQuasiAffine_basicOpen _
    · intro X Y _ f S hS hS'
      apply_fun Ideal.map (f.appTop).hom at hS
      rw [Ideal.map_span, Ideal.map_top] at hS
      apply Scheme.IsQuasiAffine.of_span_eq_top _ _ hS
      have : ∀ i : S, Scheme.IsQuasiAffine (f ⁻¹ᵁ Y.basicOpen i.1) := hS'
      simpa [Scheme.preimage_basicOpen] using! this
  eq_targetAffineLocally' := by
    ext X Y f
    simp only [targetAffineLocally, Scheme.affineOpens, Set.coe_ofPred, Set.mem_ofPred_eq,
      Subtype.forall, isQuasiAffineHom_iff]

/-- Quasi-affineness of a morphism of schemes is Zariski-local on the target. -/
instance isZariskiLocalAtTarget_isQuasiAffineHom :
    IsZariskiLocalAtTarget (@IsQuasiAffineHom : MorphismProperty Scheme.{u}) :=
  @HasAffineProperty.instIsZariskiLocalAtTarget _ _ hasAffineProperty_isQuasiAffineHom

/-- A morphism to an affine scheme is quasi-affine if and only if its source is a quasi-affine
scheme. -/
theorem isQuasiAffineHom_iff_isQuasiAffine {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S) :
    IsQuasiAffineHom f ↔ X.IsQuasiAffine :=
  @HasAffineProperty.iff_of_isAffine _ _ hasAffineProperty_isQuasiAffineHom _ _ f _

/-- **Stacks 01SM, (1) ⟺ (2).** A morphism of schemes is quasi-affine if and only if the preimages
of the members of one affine open covering of the target are quasi-affine schemes. -/
@[stacks 01SM "(1) iff (2)"]
theorem isQuasiAffineHom_iff_of_iSup_eq_top {X S : Scheme.{u}} (f : X ⟶ S) {ι : Type*}
    (U : ι → S.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hU' : ⨆ i, U i = ⊤) :
    IsQuasiAffineHom f ↔ ∀ i, (f ⁻¹ᵁ U i).toScheme.IsQuasiAffine :=
  @HasAffineProperty.iff_of_iSup_eq_top @IsQuasiAffineHom _ hasAffineProperty_isQuasiAffineHom
    X S f ι (fun i ↦ ⟨U i, hU i⟩) hU'

/-- The source of a quasi-affine morphism to a quasi-affine scheme is quasi-affine. -/
lemma Scheme.IsQuasiAffine.of_isQuasiAffineHom {X S : Scheme.{u}} (f : X ⟶ S)
    [IsQuasiAffineHom f] [S.IsQuasiAffine] : X.IsQuasiAffine := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  refine Scheme.IsQuasiAffine.of_forall_exists_isQuasiAffine_basicOpen X fun x ↦ ?_
  obtain ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, hxt, -⟩ := (Scheme.IsQuasiAffine.isBasis_basicOpen
    S).exists_subset_of_mem_open (Set.mem_univ (f.base x)) isOpen_univ
  refine ⟨f.appTop t, ?_, ?_⟩
  · rw [← Scheme.preimage_basicOpen_top]
    exact IsQuasiAffineHom.isQuasiAffine_preimage _ ht
  · rw [← Scheme.preimage_basicOpen_top]
    exact hxt

/-- **Stacks 01SN.** A composition of quasi-affine morphisms of schemes is
quasi-affine. -/
@[stacks 01SN, ega "II 5.1.10",
  stacks 02WG "quasi affine"]
instance isQuasiAffineHom_isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition
      (@IsQuasiAffineHom : MorphismProperty Scheme.{u}) where
  comp_mem {X Y Z} f g hf hg := by
    rw [isQuasiAffineHom_iff_of_iSup_eq_top (f ≫ g) (fun i : Z.affineOpens ↦ (i : Z.Opens))
      (fun i ↦ i.2) (iSup_affineOpens_eq_top Z)]
    intro W
    have hW : (g ⁻¹ᵁ (W : Z.Opens)).toScheme.IsQuasiAffine := hg.isQuasiAffine_preimage _ W.2
    have hres : IsQuasiAffineHom (f ∣_ (g ⁻¹ᵁ (W : Z.Opens))) :=
      IsZariskiLocalAtTarget.restrict hf _
    rw [Scheme.Hom.comp_preimage]
    exact Scheme.IsQuasiAffine.of_isQuasiAffineHom (f ∣_ (g ⁻¹ᵁ (W : Z.Opens)))

/-- **Stacks 01SO.** Quasi-affine morphisms of schemes are stable under arbitrary
base change. -/
@[stacks 01SO, ega "IV 2.7.1" "(xiv)",
  stacks 02WF "quasi affine"]
instance isQuasiAffineHom_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (@IsQuasiAffineHom : MorphismProperty Scheme.{u}) :=
  @HasAffineProperty.isStableUnderBaseChange _ _ hasAffineProperty_isQuasiAffineHom <| by
    intro Z X Y S _ _ f g f' g' sq hg
    have : Y.IsQuasiAffine := hg
    have : IsAffineHom f' :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback sq inferInstance
    exact Scheme.IsQuasiAffine.of_isAffineHom f'

end AlgebraicGeometry

end
