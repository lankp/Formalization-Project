/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/ModuleFlatteningBlowup.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsCorepresentable
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.MoreOnFlatness.Etale.ElementaryNeighborhood.ProjectiveSectionsFlatAtPoint
public import SchemeTheory.MoreOnFlatness.Flattening.RaynaudGrusonInduction
public import SchemeTheory.MoreOnFlatness.Flattening.StrictTransformSchemeFlattening

/-!
# Flattening a module by a blowup

## Main results

* `AlgebraicGeometry.exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_affineCharts`: let
  `X` be quasi-compact and locally of finite presentation over a quasi-compact and quasi-separated
  scheme `S`, and `F` a quasi-coherent module of finite type on `X` that is of finite presentation
  and flat over a quasi-compact open `U` of `S`. After some `U`-admissible blowup of `S` the strict
  transform of `F` is flat and of finite presentation.

## References

* [Stacks Project, Tag 080B](https://stacks.math.columbia.edu/tag/080B)
* [Stacks Project, Tag 081N](https://stacks.math.columbia.edu/tag/081N)
* [Stacks Project, Tag 0815](https://stacks.math.columbia.edu/tag/0815)
-/

@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {S X : Scheme.{u}}

/-- A blowup in an ideal of finite type is proper and quasi-separated, and strict transforms of
quasi-coherent modules of finite type are quasi-coherent of finite type. -/
private theorem isProper_and_strictTransformSheaf_isFiniteType [QuasiSeparatedSpace S]
    (f : X ⟶ S) [LocallyOfFinitePresentation f] (F : X.Modules) [F.IsQuasicoherent]
    [F.IsFiniteType] (J : S.IdealSheafData) (hJ : J.IsFiniteType) :
    IsProper (blowUpToBase J) ∧ QuasiSeparatedSpace (blowUp J) ∧
      (DCAG.StrictTransform.sheaf f (blowUpToBase J) (exceptionalIdeal J) F).IsQuasicoherent ∧
      (DCAG.StrictTransform.sheaf f (blowUpToBase J) (exceptionalIdeal J) F).IsFiniteType ∧
      LocallyOfFinitePresentation (pullback.snd f (blowUpToBase J)) := by
  have := isProper_blowUpToBase_of_fg J hJ
  exact ⟨this, quasiSeparatedSpace_of_quasiSeparated (blowUpToBase J),
    inferInstance, isFiniteType_strictTransformSheaf f J F,
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f (blowUpToBase J)) inferInstance⟩

/-- Let `F` be of finite presentation and flat over `U`.  Some blowup in a centre of finite
presentation with support the complement of `U` makes the strict transform of `F` flat. -/
theorem exists_flatteningCentre_supportSet_eq_compl [CompactSpace S] [QuasiSeparatedSpace S]
    [CompactSpace X] (f : X ⟶ S) [LocallyOfFinitePresentation f] (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] (U : S.Opens) (hU : IsCompact (U : Set S))
    (hFfp : ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F).IsFinitePresentation)
    (hFflat : IsFlatOver (f ∣_ U).toLRSHom.toShHom
      ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F)) :
    ∃ K : S.IdealSheafData, FinitePresentation K.subschemeι ∧
      K.supportSet = (U : Set S)ᶜ ∧
      IsFlatOver (pullback.snd f (blowUpToBase K)).toLRSHom.toShHom
        (DCAG.StrictTransform.sheaf f (blowUpToBase K) (exceptionalIdeal K) F) := by
  obtain ⟨J, hJft, hJsupp⟩ := exists_isFiniteType_support_eq_compl _ U hU
  have hJfp : FinitePresentation J.subschemeι :=
    (finitePresentation_subschemeι_iff_isFiniteType J).mpr hJft
  have hJdisj : Disjoint (U : Set S) (J.support : Set S) := by
    rw [hJsupp]
    exact disjoint_compl_right
  obtain ⟨_, _, _, _, _⟩ := isProper_and_strictTransformSheaf_isFiniteType f F J hJft
  have : CompactSpace (blowUp J) := QuasiCompact.compactSpace_of_compactSpace (blowUpToBase J)
  have : CompactSpace (DCAG.StrictTransform.baseChange f (blowUpToBase J)) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst f (blowUpToBase J))
  obtain ⟨I, hIfp, hIdisj, hIflat⟩ :=
    hasFlatteningCentre_of_isFlatOver
      (pullback.snd f (blowUpToBase J))
      (DCAG.StrictTransform.sheaf f (blowUpToBase J) (exceptionalIdeal J) F)
      (blowUpToBase J ⁻¹ᵁ U) ((blowUpToBase J).isCompact_preimage hU)
      (isFinitePresentation_strictTransformSheaf_on_admissible_open f J F U hJdisj hFfp)
      (isFlatOver_strictTransformSheaf_on_admissible_open f J F inferInstance U hJdisj hFflat)
  obtain ⟨K, hKfp, hKdisj, hKsupp, ⟨e⟩⟩ :=
    DCAG.Blowup.exists_centre_of_successive U J hJfp hJdisj I hIfp
      hIdisj
  refine ⟨K, hKfp, subset_antisymm (fun x hx hxU ↦ Set.disjoint_left.mp hKdisj hxU hx) ?_,
    isFlatOver_strictTransformSheaf_of_iterated f J K I hKsupp e F hIflat⟩
  rw [hKsupp, ← hJsupp]
  exact Set.subset_union_left

/-- If the centre `K` has support the complement of `U`, then the inverse image of `U` in the blowup
is scheme-theoretically dense. -/
private theorem isSchemeTheoreticallyDense_preimage_of_supportSet_eq (K : S.IdealSheafData)
    {U : S.Opens} (hK : K.supportSet = (U : Set S)ᶜ) :
    Scheme.Opens.IsSchemeTheoreticallyDense (blowUpToBase K ⁻¹ᵁ U) := by
  have h : (exceptionalIdeal K).support.compl = blowUpToBase K ⁻¹ᵁ U := by
    refine TopologicalSpace.Opens.ext (Set.ext fun y ↦ ?_)
    change y ∉ ((K.comap (blowUpToBase K)).support : Set (blowUp K)) ↔ blowUpToBase K y ∈ U
    rw [Scheme.IdealSheafData.support_comap]
    change blowUpToBase K y ∉ K.supportSet ↔ _
    rw [hK]
    exact Set.notMem_compl_iff
  exact h ▸ DCAG.Divisors.isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor
    (exceptionalIdeal K) (DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal K)

/-- Let `S` be quasi-compact and quasi-separated, `f : X ⟶ S` locally of finite presentation with
`X` quasi-compact, and `F` a quasi-coherent module of finite type on `X` that is of finite
presentation and flat over a quasi-compact open `U` of `S`.  Some blowup of `S` in an ideal of
finite presentation with support outside `U` makes the strict transform of `F` flat and of finite
presentation. -/
@[stacks 0815]
theorem exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_affineCharts
    [CompactSpace S] [QuasiSeparatedSpace S] [CompactSpace X] (f : X ⟶ S)
    [LocallyOfFinitePresentation f] (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (U : S.Opens) (hU : IsCompact (U : Set S))
    (hFfp : ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F).IsFinitePresentation)
    (hFflat : IsFlatOver (f ∣_ U).toLRSHom.toShHom
      ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F)) :
    ∃ I : S.IdealSheafData,
      FinitePresentation I.subschemeι ∧
      Disjoint (U : Set S) (I.support : Set S) ∧
      DCAG.Blowup.IsAdmissibleBlowup U (blowUpToBase I) ∧
      (DCAG.StrictTransform.sheaf f (blowUpToBase I)
        (exceptionalIdeal I) F).IsFinitePresentation ∧
      IsFlatOver (pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
        (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F) := by
  obtain ⟨K, hK, hKs, hKf⟩ := exists_flatteningCentre_supportSet_eq_compl f F U hU hFfp hFflat
  have hKU : Disjoint (U : Set S) (K.support : Set S) := by
    change Disjoint _ K.supportSet
    rw [hKs]
    exact disjoint_compl_right
  obtain ⟨_, _, _, _, _⟩ := isProper_and_strictTransformSheaf_isFiniteType f F K
    ((finitePresentation_subschemeι_iff_isFiniteType K).mp hK)
  refine ⟨K, hK, hKU, (DCAG.Blowup.isAdmissibleBlowup_iff U (blowUpToBase K)).mpr
    ⟨K, hK, hKU, Iso.refl _, Category.id_comp _⟩, ?_, hKf⟩
  exact
    FinitePresentationFromDenseOpen.isFinitePresentation_of_isFlatOver_of_retrocompact_dense_open
    (pullback.snd f (blowUpToBase K)) _ hKf (blowUpToBase K ⁻¹ᵁ U)
    (((blowUpToBase K).isCompact_preimage hU).isRetrocompact (blowUpToBase K ⁻¹ᵁ U).isOpen)
    (isSchemeTheoreticallyDense_preimage_of_supportSet_eq K hKs)
    (isFinitePresentation_strictTransformSheaf_on_admissible_open f K F U hKU hFfp)

end AlgebraicGeometry
