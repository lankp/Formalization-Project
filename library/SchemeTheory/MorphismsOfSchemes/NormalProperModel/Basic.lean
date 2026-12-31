/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormalProperModel/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Noetherian.Spec
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Data.List.TFAE
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.CommutativeAlgebra.Nagata.MonogenicN1
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.Nagata
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.FiniteType
public import SchemeTheory.MorphismsOfSchemes.Normalization.Japanese
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.Varieties.Defs.Basic

/-!
# The normalization of a variety

## Main results

* `AlgebraicGeometry.Scheme.isIso_normalization_restrict_of_isNormal`: the normalization of a scheme
  is an isomorphism over every normal open.
* `AlgebraicGeometry.exists_normal_properVariety_model`: a normal scheme that is open in a proper
  variety is open in a normal proper variety.

## References

* [Stacks Project, Tag 0BXR](https://stacks.math.columbia.edu/tag/0BXR)
* [Stacks Project, Tag 035B](https://stacks.math.columbia.edu/tag/035B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace Scheme

/-- The normalization of a reduced scheme is an isomorphism over an affine open whose ring is
normal. -/
theorem isIso_normalization_restrict_of_isNormalRing (X : Scheme.{u}) [IsReduced X]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    {U : X.Opens} (hU : IsAffineOpen U) (hnorm : IsNormalRing Γ(X, U)) :
    IsIso (X.normalization hX ∣_ U) := by
  have hredU : _root_.IsReduced Γ(X, U) := IsReduced.component_reduced U
  have hbij : Function.Bijective
      (algebraMap Γ(X, U) (integralClosure Γ(X, U) (FractionRing Γ(X, U)))) := by
    refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
    · exact IsLocalization.injective (M := nonZeroDivisors Γ(X, U))
        (FractionRing Γ(X, U)) le_rfl (congrArg Subtype.val hab)
    · obtain ⟨a, ha⟩ := hnorm.exists_algebraMap_eq_of_isIntegral b.2
      exact ⟨a, Subtype.ext ha⟩
  have hiso : IsIso (CommRingCat.ofHom
      (algebraMap Γ(X, U) (integralClosure Γ(X, U) (FractionRing Γ(X, U))))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have hchart := preimageNormalizationIsoSpecIntegralClosure_hom_comp hX U hU.isoSpec.symm
  have heq : (X.normalization hX ∣_ U) =
      ((preimageNormalizationIsoSpecIntegralClosure hX U hU.isoSpec.symm).hom ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap Γ(X, U) (integralClosure Γ(X, U) (FractionRing Γ(X, U)))))) ≫
        hU.isoSpec.inv := by
    rw [hchart]
    simp
  rw [heq]
  infer_instance

/-- The ring of an affine open of a normal scheme is normal. -/
private theorem isNormalRing_of_isNormal_of_affineOpen (X : Scheme.{u}) (hX : IsNormal X)
    (V : X.affineOpens) : IsNormalRing Γ(X, V.1) :=
  (((isNormal_tfae X).out 1 2).mp hX : ∀ V : X.affineOpens, IsNormalRing Γ(X, V.1)) V

/-- The normalization of a reduced scheme is an isomorphism over every normal open. -/
private theorem isIso_normalization_restrict_of_isNormal_of_isReduced (X : Scheme.{u})
    [IsReduced X]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (W : X.Opens) (hW : IsNormal W.toScheme) :
    IsIso (X.normalization hX ∣_ W) := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := .isomorphisms Scheme) fun w ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hwV, -⟩ :=
    W.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
  refine ⟨V, hwV, ?_⟩
  rw [MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
    (morphismRestrictRestrict (X.normalization hX) W V)]
  exact X.isIso_normalization_restrict_of_isNormalRing hX (hV.image_of_isOpenImmersion W.ι)
    (isNormalRing_of_isNormal_of_affineOpen W.toScheme hW ⟨V, hV⟩)

/-- The normalization of a scheme is an isomorphism over every normal open. -/
theorem isIso_normalization_restrict_of_isNormal (X : Scheme.{u})
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (W : X.Opens) (hW : IsNormal W.toScheme) :
    IsIso (X.normalization hX ∣_ W) := by
  have _ : IsReduced X.nilradical.subscheme := by
    rw [Scheme.nilradical]
    infer_instance
  have hsurj : Surjective X.nilradical.subschemeι := ⟨fun x ↦ Set.mem_range.mp
    (by rw [X.nilradical.range_subschemeι, Scheme.support_nilradical]; trivial)⟩
  have _ : Surjective (X.nilradical.subschemeι ∣_ W) :=
    IsZariskiLocalAtTarget.restrict hsurj W
  have _ : IsReduced W.toScheme := isReduced_of_isNormal W.toScheme
  have h3 : IsIso (X.nilradical.subschemeι ∣_ W) :=
    isIso_of_isClosedImmersion_of_surjective _
  have h2 : IsIso (X.nilradical.subscheme.normalization
      (X.finite_irreducibleComponents_reduction hX) ∣_ (X.nilradical.subschemeι ⁻¹ᵁ W)) :=
    isIso_normalization_restrict_of_isNormal_of_isReduced _
      (X.finite_irreducibleComponents_reduction hX) _
      (isNormal_of_iso (asIso (X.nilradical.subschemeι ∣_ W)))
  obtain ⟨e, he⟩ := X.exists_normalizationScheme_iso_reduction hX
  have h1 : IsIso (e.hom ∣_ (X.nilradical.subscheme.normalization
      (X.finite_irreducibleComponents_reduction hX) ≫ X.nilradical.subschemeι) ⁻¹ᵁ W) :=
    inferInstance
  rw [← he, morphismRestrict_comp, morphismRestrict_comp]
  exact IsIso.comp_isIso' h1 (IsIso.comp_isIso' h2 h3)

/-- An open immersion `X ⟶ Y` of a normal scheme `X` factors through an open immersion of `X` into
the normalization of `Y`. -/
theorem exists_isOpenImmersion_normalization_of_isNormal {X Y : Scheme.{u}}
    (hY : ∀ U : Y.Opens, IsCompact (U : Set Y) → (irreducibleComponents U).Finite)
    (i : X ⟶ Y) [IsOpenImmersion i] [IsNormal X] :
    ∃ j : X ⟶ Y.normalizationScheme hY, IsOpenImmersion j ∧ j ≫ Y.normalization hY = i := by
  set W : Y.Opens := i.opensRange with hWdef
  have hWn : IsNormal W.toScheme := isNormal_of_iso i.isoOpensRange.symm
  have hiso : IsIso (Y.normalization hY ∣_ W) :=
    Y.isIso_normalization_restrict_of_isNormal hY W hWn
  refine ⟨i.isoOpensRange.hom ≫ inv (Y.normalization hY ∣_ W) ≫
    (Y.normalization hY ⁻¹ᵁ W).ι, inferInstance, ?_⟩
  rw [Category.assoc, Category.assoc, ← morphismRestrict_ι (Y.normalization hY) W,
    IsIso.inv_hom_id_assoc]
  exact i.isoOpensRange_hom_ι

end Scheme

/-- An integral Nagata scheme is Japanese. -/
theorem isJapaneseScheme_of_isNagataScheme (X : Scheme.{u}) [IsIntegral X]
    (hX : IsNagataScheme X) : IsJapaneseScheme X := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hX x
  refine ⟨U, hxU, ?_⟩
  have : IsDomain Γ(X, (U : X.Opens)) :=
    @IsIntegral.component_integral X _ (U : X.Opens) ⟨⟨x, hxU⟩⟩
  exact hU.isJapaneseRing

/-- A variety over a field is Japanese. -/
theorem isJapaneseScheme_of_isVariety (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsVariety k f] : IsJapaneseScheme X :=
  isJapaneseScheme_of_isNagataScheme X (isNagataScheme_of_locallyOfFiniteType_over_field k f)

/-- The normalization of a variety over a field is finite ([Stacks, Tag 0BXR], part (1)). -/
theorem isFinite_normalization_of_isVariety (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsVariety k f]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    IsFinite (X.normalization hX) :=
  normalization_isFinite X (isJapaneseScheme_of_isVariety k f)

/-- The opens of an integral scheme have finitely many irreducible components. -/
theorem finite_irreducibleComponents_of_isIntegral (X : Scheme.{u}) [IsIntegral X] :
    ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite := by
  intro U _
  cases isEmpty_or_nonempty U with
  | inl hU =>
      rw [Set.finite_def]
      have : IsEmpty U := hU
      exact ⟨⟨∅, fun C ↦ isEmptyElim (C.2.1.nonempty.some)⟩⟩
  | inr hU =>
      have : Nonempty U := hU
      rw [irreducibleComponents_eq_singleton]
      exact Set.finite_singleton _

/-- Let `X` be a normal scheme that is open in a proper variety over a field `k`. Then `X` is open
in a normal proper variety over `k` ([Stacks, Tag 0BXR], part (4)). -/
theorem exists_normal_properVariety_model (k : Type u) [Field k] {X Xbar : Scheme.{u}}
    (f : Xbar ⟶ Spec (.of k)) [IsProperVariety k f] (i : X ⟶ Xbar) [IsOpenImmersion i]
    [IsNormal X] :
    ∃ (Z : Scheme.{u}) (g : Z ⟶ Spec (.of k)) (_ : IsProperVariety k g)
      (_ : ∀ V : Z.affineOpens, IsIntegrallyClosed Γ(Z, V.1)) (j : X ⟶ Z)
      (_ : IsOpenImmersion j), j ≫ g = i ≫ f := by
  have hfin := finite_irreducibleComponents_of_isIntegral Xbar
  set ν := Xbar.normalization hfin with hνdef
  have hνfinite : IsFinite ν := isFinite_normalization_of_isVariety k f hfin
  obtain ⟨j, hj, hjν⟩ :=
    Scheme.exists_isOpenImmersion_normalization_of_isNormal hfin i
  refine ⟨Xbar.normalizationScheme hfin, ν ≫ f, ?_, fun V ↦ ?_, j, hj, ?_⟩
  · exact { }
  · exact (Scheme.isNormalRing_of_isNormal_of_affineOpen _ (Xbar.isNormal_normalizationScheme hfin)
      V).isIntegrallyClosed
  · rw [← Category.assoc, hjν]

end AlgebraicGeometry
