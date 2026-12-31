/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeIdealOfQuasiCompactOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentIrreducibleIdealInjection
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSupportSeparation
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtensionQcqs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePushforwardQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InjectiveQuasicoherentPushforward
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Schemes.IdealSheafComapMul

/-!
# A quasi-compact open subspace is the complement of an ideal of finite type

Let `X` be a quasi-compact and quasi-separated algebraic space and `U ⊆ X` a quasi-compact open
subspace.  There is a quasi-coherent ideal `ℐ ⊆ 𝒪_X` of finite type with `|X| ∖ |U| = |V(ℐ)|`: the
ideal of the reduced closed subspace on `|X| ∖ |U|` is `𝒪_U` over `U`, and it has a quasi-coherent
submodule of finite type with the same restriction to `U`, by
`AlgebraicGeometry.Space.exists_finiteTypeQuasicoherentSubobject_extension` (Stacks 0853).

## Main results

* `AlgebraicGeometry.Space.isIso_etaleModulePullback_map_idealSheaf_ι`
* `AlgebraicGeometry.Space.hasFiniteTypeQuasicoherentIdealZeroLocus_of_isQuasiCompactSpace`

## References

* [Stacks Project, Tag 0855](https://stacks.math.columbia.edu/tag/0855)
* [Stacks Project, Tag 0853](https://stacks.math.columbia.edu/tag/0853)
* [Stacks Project, Tag 03IQ](https://stacks.math.columbia.edu/tag/03IQ)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `g : Y ⟶ X` be étale and `I` an ideal of `𝒪_X` whose unit locus contains the image of `Y`.
Then `I` is `𝒪_X` on the charts of `Y`. -/
theorem idealSheaf_obj_smallEtalePostcomp_eq_top {Y X : AlgebraicSpaces B S hS} (g : Y ⟶ X)
    (hg : IsEtale B S hS g.hom)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hI : Set.range (pointsMap B S hS Y.1 g.hom) ⊆ idealUnitLocus B S hS X I)
    (V : SmallEtale B S hS Y.1) :
    I.obj (op ((smallEtalePostcomp B S hS g hg).obj V)) = ⊤ := by
  refine idealSheaf_obj_eq_top_of_range_subset_idealUnitLocus B S hS X I _ ?_
  rintro _ ⟨y, rfl⟩
  exact hI ⟨pointsMap B S hS _ V.1.hom y, (pointsMap_comp_apply B S hS V.1.hom g.hom y).symm⟩

/-- If an ideal is `𝒪_X` on a chart, its inclusion is surjective on the sections over that chart. -/
theorem surjective_idealSheaf_ι_val_app (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (W : SmallEtale B S hS X.1) (hW : I.obj (op W) = ⊤) :
    Function.Surjective (I.ι.val.app (op W)) :=
  fun z ↦ ⟨⟨z, by rw [hW]; exact Submodule.mem_top⟩, rfl⟩

/-- If an ideal of `𝒪_X` is `𝒪_X` on the charts of `Y`, for `Y` étale over `X`, then its restriction
to `Y` is `𝒪_Y`. -/
theorem isIso_etaleModulePullback_map_idealSheaf_ι {Y X : AlgebraicSpaces B S hS} (g : Y ⟶ X)
    (hg : IsEtale B S hS g.hom)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hI : ∀ V : SmallEtale B S hS Y.1,
      I.obj (op ((smallEtalePostcomp B S hS g hg).obj V)) = ⊤) :
    IsIso ((etaleModulePullback.{u, u} B S hS g hg).map I.ι) := by
  have : Mono I.ι.val := (SheafOfModules.forget _).map_mono I.ι
  refine DCAG.SheafOfModulesEvaluation.isIso_of_forall_isIso_evaluation _ _ fun V ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨PresheafOfModules.injective_of_mono I.ι.val
      (op ((smallEtalePostcomp B S hS g hg).obj V.unop)), ?_⟩
  exact surjective_idealSheaf_ι_val_app B S hS X I
    ((smallEtalePostcomp B S hS g hg).obj V.unop) (hI V.unop)

/-- The restriction of the structure sheaf along an étale morphism is of finite type. -/
theorem isFiniteType_etaleModulePullback_unit {Y X : AlgebraicSpaces B S hS} (g : Y ⟶ X)
    (hg : IsEtale B S hS g.hom) :
    ((etaleModulePullback.{u, u} B S hS g hg).obj
      (SheafOfModules.unit (structureRingSheaf B S hS X) :
        Modules.{u, u} B S hS X.1 X.2)).IsFiniteType :=
  have hOX : SheafOfModules.IsFiniteTypeOnSite
      (SheafOfModules.unit (structureRingSheaf B S hS X) : Modules.{u, u} B S hS X.1 X.2) :=
    DCAG.SheafOfModules.isFiniteTypeOnSite_of_isFiniteType _ inferInstance
  (DCAG.SheafOfModules.isFiniteType_of_isFiniteTypeOnSite _
    (isFiniteTypeOnSite_modulePullback B S hS g _ hOX)).of_iso
      ((modulePullbackIsoEtaleModulePullback B S hS g hg).app _)

/-- If an ideal of `𝒪_X` is `𝒪_X` on the charts of `Y`, for `Y` étale over `X`, then its unit locus
contains the image of `Y`. -/
private theorem range_pointsMap_subset_idealUnitLocus {Y X : AlgebraicSpaces B S hS} (g : Y ⟶ X)
    (hg : IsEtale B S hS g.hom)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hI : ∀ V : SmallEtale B S hS Y.1, I.obj (op ((smallEtalePostcomp B S hS g hg).obj V)) = ⊤) :
    Set.range (pointsMap B S hS Y.1 g.hom) ⊆ idealUnitLocus B S hS X I := by
  obtain ⟨A, a, ha, ha'⟩ := Y.2.exists_atlas
  rintro _ ⟨y, rfl⟩
  obtain ⟨w, rfl⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS Y.1 Y.2 A a).1 ha y
  exact range_subset_idealUnitLocus_of_eq_top B S hS X I
    ((smallEtalePostcomp B S hS g hg).obj ⟨CostructuredArrow.mk a, ha'⟩)
    (hI ⟨CostructuredArrow.mk a, ha'⟩) ⟨w, pointsMap_comp_apply B S hS a g.hom w⟩

/-- Let `J` be a quasi-coherent ideal of `𝒪_X` that is `𝒪_X` over a quasi-compact open subspace `U`.
Then `J` contains a quasi-coherent ideal of finite type that is `𝒪_X` over `U`. -/
private theorem exists_isFiniteTypeQuasicoherentIdeal_le
    (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1) {U : Subfunctor X.1}
    (hU : IsOpenSubspace B S hS U) (hUqc : IsQuasiCompactSpace B S hS U.toFunctor)
    (J : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hJq : J.toSheafOfModules.IsQuasicoherentOnSite)
    (hJ : ∀ V, J.obj (op ((smallEtalePostcomp B S hS (openSubspaceHom B S hS U hU)
      (isEtale_openSubspaceHom B S hS U hU)).obj V)) = ⊤) :
    ∃ I ≤ J, IsFiniteTypeQuasicoherentIdeal B S hS X I ∧
      ∀ V, I.obj (op ((smallEtalePostcomp B S hS (openSubspaceHom B S hS U hU)
        (isEtale_openSubspaceHom B S hS U hU)).obj V)) = ⊤ := by
  have hj := isEtale_openSubspaceHom B S hS U hU
  let P := etaleModulePullback.{u, u} B S hS (openSubspaceHom B S hS U hU) hj
  have := isIso_etaleModulePullback_map_idealSheaf_ι B S hS _ hj J hJ
  have hft : (P.obj J.toSheafOfModules).IsFiniteType :=
    (isFiniteType_etaleModulePullback_unit B S hS _ hj).of_iso (asIso (P.map J.ι)).symm
  let e := DCAG.SheafOfModules.monoRangeIso (𝟙 (P.obj J.toSheafOfModules)) inferInstance
  obtain ⟨K, hKq, hKft, hK⟩ := exists_etaleSubmodule_extension B S hS X hXqc hXqs U hU hUqc
    J.toSheafOfModules hJq _ (SheafOfModules.IsQuasicoherentOnSite.of_iso e
      (isQuasicoherentOnSite_etaleModulePullback B S hS _ hj J.toSheafOfModules hJq))
    (hft.of_iso e)
  let L : SheafOfModules.{u} (structureRingSheaf B S hS X) := K.toSheafOfModules
  let m : L ⟶ J.toSheafOfModules := K.ι
  have : Mono m := SheafOfModules.Submodule.instMonoι K
  have hm : Mono (m ≫ J.ι) := mono_comp m J.ι
  have eI := DCAG.SheafOfModules.monoRangeIso (m ≫ J.ι) hm
  refine ⟨_, DCAG.SheafOfModules.monoRange_le (m ≫ J.ι) hm J m rfl,
    ⟨SheafOfModules.IsQuasicoherentOnSite.of_iso eI hKq,
      DCAG.SheafOfModules.isFiniteTypeOnSite_of_isFiniteType _ (hKft.of_iso eI)⟩,
    fun V ↦ LinearMap.range_eq_top.2
      ((surjective_idealSheaf_ι_val_app B S hS X J _ (hJ V)).comp fun z ↦ ?_)⟩
  have hz : z ∈ (etaleSubmoduleRestrict B S hS _ hj K).obj (op V) := by
    rw [hK]
    exact ⟨z, rfl⟩
  exact ⟨⟨z, hz⟩, rfl⟩

/-- Let `X` be a quasi-compact and quasi-separated algebraic space and `U ⊆ X` a quasi-compact open
subspace.  There is a quasi-coherent ideal `ℐ ⊆ 𝒪_X` of finite type with `|X| ∖ |U| = |V(ℐ)|`. -/
@[stacks 0855 "part (2) implies part (3)"]
theorem hasFiniteTypeQuasicoherentIdealZeroLocus_of_isQuasiCompactSpace (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    {U : Subfunctor X.1} (hU : IsOpenSubspace B S hS U)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor) :
    HasFiniteTypeQuasicoherentIdealZeroLocus B S hS X U := by
  have hj := isEtale_openSubspaceHom B S hS U hU
  obtain ⟨J, hJq, hJ⟩ := exists_isQuasicoherentOnSite_idealZeroLocus_eq B S hS X _
    (isOpen_range_pointsMap_of_isOpenImmersion B S hS U.ι hU.2).isClosed_compl
  obtain ⟨I, hIJ, hI, hItop⟩ := exists_isFiniteTypeQuasicoherentIdeal_le B S hS X hXqc hXqs hU
    hUqc J hJq (idealSheaf_obj_smallEtalePostcomp_eq_top B S hS _ hj J (compl_injective hJ).ge)
  refine ⟨I, hI, Set.Subset.antisymm ?_ ?_⟩
  · rw [← hJ]
    exact idealZeroLocus_antitone B S hS X hIJ
  · exact Set.compl_subset_compl.2 (range_pointsMap_subset_idealUnitLocus B S hS _ hj I hItop)

end AlgebraicGeometry.Space

end
