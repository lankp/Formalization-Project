/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Compactification/StrictTransformOpenSubscheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk
public import SchemeTheory.Divisors.AdmissibleComposition
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.AffineBlowupCharts
public import SchemeTheory.Divisors.IsoOffCentre
public import SchemeTheory.Divisors.LocallyPrincipalAffineComplement
public import SchemeTheory.Divisors.RelativeProjSituation.QuasiCompact
public import SchemeTheory.Divisors.StrictTransformIsoOverOpen
public import SchemeTheory.MoreOnFlatness.BlowingUp.FiniteTypeIdealSheaf
public import SchemeTheory.MoreOnFlatness.ExtendingFromOpen.OpenImmersion
public import SchemeTheory.MoreOnFlatness.Flattening.FiniteTypeStrictTransformFlattening
public import SchemeTheory.MoreOnFlatness.SubschemeFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.AffineExtend.Induction
public import SchemeTheory.PropertiesOfSchemes.ExtendIdealSheaf
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Capture
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Operations
public import SchemeTheory.Schemes.IdealSheafComapMul
public import SchemeTheory.Schemes.QuasiCoherent.FiniteTypeIdealSheaf

/-!
# Strict transforms that are open subschemes

Let `f : X ⟶ S` be a separated morphism of finite type to a quasi-compact and
quasi-separated scheme and `U` a quasi-compact open of `S` over which `f` is an isomorphism.

## Main results

* `AlgebraicGeometry.exists_isAdmissibleBlowup_isOpenImmersion_strictTransform`: there is a
  `U`-admissible blowup of `S` in which the strict transform of `X` is an open subscheme.

## References

* [Stacks Project, Tag 080I](https://stacks.math.columbia.edu/tag/080I)
* [Stacks Project, Tag 080Y](https://stacks.math.columbia.edu/tag/080Y)
* [Stacks Project, Tag 081M](https://stacks.math.columbia.edu/tag/081M)
* [Stacks Project, Tag 081R](https://stacks.math.columbia.edu/tag/081R)
* [Stacks Project, Tag 081S](https://stacks.math.columbia.edu/tag/081S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `J` be a centre on `S` with support the complement of `U`.  In every blowup of the blowup in
`J` the inverse image of `U` is scheme-theoretically dense and retrocompact. -/
private theorem isSchemeTheoreticallyDense_and_isRetrocompact_preimage {S : Scheme.{u}}
    {U : S.Opens} (J : S.IdealSheafData) (hJsupp : (J.support : Set S) = (U : Set S)ᶜ)
    (K : (blowUp J).IdealSheafData) :
    Scheme.Opens.IsSchemeTheoreticallyDense
        (blowUpToBase K ⁻¹ᵁ (blowUpToBase J ⁻¹ᵁ U) : (blowUp K).Opens) ∧
      IsRetrocompact
        ((blowUpToBase K ⁻¹ᵁ (blowUpToBase J ⁻¹ᵁ U) : (blowUp K).Opens) : Set (blowUp K)) := by
  have hEcart : DCAG.Divisors.IsEffectiveCartierDivisor
      ((exceptionalIdeal J).comap (blowUpToBase K)) :=
    isPullbackDefined_blowUpToBase (I := K) (exceptionalIdeal J) inferInstance
  have hU₂eq : (blowUpToBase K ⁻¹ᵁ (blowUpToBase J ⁻¹ᵁ U) : (blowUp K).Opens) =
      ((exceptionalIdeal J).comap (blowUpToBase K)).support.compl := by
    apply SetLike.coe_injective
    have hcomap : ∀ {Y Z : Scheme.{u}} (g : Y ⟶ Z) (I : Z.IdealSheafData),
        ((I.comap g).support : Set Y) = g.base ⁻¹' (I.support : Set Z) := fun _ _ ↦
      congrArg SetLike.coe (Scheme.IdealSheafData.support_comap _ _)
    simp only [exceptionalIdeal, TopologicalSpace.Closeds.coe_compl, hcomap, hJsupp,
      Set.preimage_compl, compl_compl]
    rfl
  have := DCAG.Divisors.isAffineHom_compl_of_isEffectiveCartierDivisor _ hEcart
  rw [hU₂eq]
  exact ⟨DCAG.Divisors.isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor _ hEcart,
    DCAG.StrictTransform.isRetrocompact_of_quasiCompact_ι _⟩

/-- Let `J` be a centre on `S` with support the complement of `U` and `f` an isomorphism over `U`.
There is an admissible blowup of the blowup in `J` in which the strict transform of the strict
transform of `X` is an open subscheme. -/
private theorem exists_isOpenImmersion_strictTransform_strictTransform {X S : Scheme.{u}}
    (f : X ⟶ S) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [CompactSpace S]
    [QuasiSeparatedSpace S] (U : S.Opens) (hU : IsCompact (U : Set S)) [IsIso (f ∣_ U)]
    (J : S.IdealSheafData) (hJft : J.IsFiniteType)
    (hJsupp : (J.support : Set S) = (U : Set S)ᶜ) :
    ∃ K : (blowUp J).IdealSheafData, FinitePresentation K.subschemeι ∧
      Disjoint ((blowUpToBase J ⁻¹ᵁ U : (blowUp J).Opens) : Set (blowUp J))
        (K.support : Set (blowUp J)) ∧
          IsOpenImmersion (strictTransformToBlowUp (strictTransformToBlowUp f J) K) := by
  have hJdisj : Disjoint (U : Set S) (J.support : Set S) := hJsupp ▸ disjoint_compl_right
  have : IsProper (blowUpToBase J) := isProper_blowUpToBase_of_fg J hJft
  have : CompactSpace (blowUp J) := QuasiCompact.compactSpace_of_compactSpace (blowUpToBase J)
  have : QuasiSeparatedSpace (blowUp J) :=
    quasiSeparatedSpace_of_quasiSeparated (blowUpToBase J)
  have hU₁ : IsCompact ((blowUpToBase J ⁻¹ᵁ U : (blowUp J).Opens) : Set (blowUp J)) :=
    QuasiCompact.isCompact_preimage (f := blowUpToBase J) (U : Set S) U.2 hU
  have : IsSeparated (strictTransformToBlowUp f J) := isSeparated_strictTransformToBlowUp f J
  have : LocallyOfFiniteType (strictTransformToBlowUp f J) :=
    locallyOfFiniteType_strictTransformToBlowUp f J
  have : QuasiCompact (strictTransformToBlowUp f J) := quasiCompact_strictTransformToBlowUp f J
  have : QuasiSeparated (strictTransformToBlowUp f J) :=
    quasiSeparated_strictTransformToBlowUp f J
  have : IsIso (strictTransformToBlowUp f J ∣_ (blowUpToBase J ⁻¹ᵁ U)) :=
    isIso_strictTransformToBlowUp_morphismRestrict f J U hJdisj
  obtain ⟨K, hKfp, hKdisj, -, hKflat⟩ :=
    exists_isAdmissibleBlowup_flat_strictTransform_of_locallyOfFiniteType
      (strictTransformToBlowUp f J) (blowUpToBase J ⁻¹ᵁ U) hU₁
  have : IsSeparated (strictTransformToBlowUp (strictTransformToBlowUp f J) K) :=
    isSeparated_strictTransformToBlowUp (strictTransformToBlowUp f J) K
  have : LocallyOfFiniteType (strictTransformToBlowUp (strictTransformToBlowUp f J) K) :=
    locallyOfFiniteType_strictTransformToBlowUp (strictTransformToBlowUp f J) K
  have : Flat (strictTransformToBlowUp (strictTransformToBlowUp f J) K) := hKflat
  have : IsIso (strictTransformToBlowUp (strictTransformToBlowUp f J) K ∣_
      (blowUpToBase K ⁻¹ᵁ (blowUpToBase J ⁻¹ᵁ U))) :=
    isIso_strictTransformToBlowUp_morphismRestrict (strictTransformToBlowUp f J) K
      (blowUpToBase J ⁻¹ᵁ U) hKdisj
  obtain ⟨hU₂dense, hU₂retro⟩ := isSchemeTheoreticallyDense_and_isRetrocompact_preimage J hJsupp K
  exact ⟨K, hKfp, hKdisj, isOpenImmersion_of_isIso_morphismRestrict _ _ hU₂retro hU₂dense⟩

/-- Let `f : X ⟶ S` be separated and of finite type, `S` quasi-compact and quasi-separated and `U` a
quasi-compact open of `S` over which `f` is an isomorphism.  There is a centre `M` on `S`, finitely
presented and with support outside `U`, such that the strict transform of `X` is an open subscheme
of the blowup in `M`. -/
@[stacks 081S]
theorem exists_isAdmissibleBlowup_isOpenImmersion_strictTransform {X S : Scheme.{u}} (f : X ⟶ S)
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    [CompactSpace S] [QuasiSeparatedSpace S] (U : S.Opens) (hU : IsCompact (U : Set S))
    [IsIso (f ∣_ U)] :
    ∃ M : S.IdealSheafData, FinitePresentation M.subschemeι ∧
      Disjoint (U : Set S) (M.support : Set S) ∧
        DCAG.Blowup.IsAdmissibleBlowup U (blowUpToBase M) ∧
          IsOpenImmersion (strictTransformToBlowUp f M) := by
  obtain ⟨J, hJft, hJsupp⟩ := exists_isFiniteType_support_eq_compl _ U hU
  have hJfp : FinitePresentation J.subschemeι :=
    (finitePresentation_subschemeι_iff_isFiniteType J).mpr hJft
  have hJdisj : Disjoint (U : Set S) (J.support : Set S) := hJsupp ▸ disjoint_compl_right
  obtain ⟨K, hKfp, hKdisj, hopen₂⟩ :=
    exists_isOpenImmersion_strictTransform_strictTransform f U hU J hJft hJsupp
  obtain ⟨M, hMfp, hMdisj, hMsupp, ⟨e⟩⟩ :=
    DCAG.Blowup.exists_centre_of_successive U J hJfp hJdisj
      K hKfp hKdisj
  obtain ⟨g, -, hg⟩ := DCAG.StrictTransform.strictTransform_comp_blowUp f J M K hMsupp e
  have hiso : IsIso e.hom.left := by
    change IsIso ((Over.forget S).map e.hom)
    infer_instance
  have hg' : g.hom ≫ strictTransformToBlowUp f M =
      strictTransformToBlowUp (strictTransformToBlowUp f J) K ≫ e.hom.left := by
    simpa only [strictTransformToBlowUp, Category.assoc] using hg
  have h₃ : IsOpenImmersion (g.hom ≫ strictTransformToBlowUp f M) := by
    rw [hg']
    infer_instance
  exact ⟨M, hMfp, hMdisj, (DCAG.Blowup.isAdmissibleBlowup_iff U _).mpr
    ⟨M, hMfp, hMdisj, Iso.refl _, Category.id_comp _⟩,
    (MorphismProperty.cancel_left_of_respectsIso (P := @IsOpenImmersion) g.hom
      (strictTransformToBlowUp f M)).1 h₃⟩

end AlgebraicGeometry
