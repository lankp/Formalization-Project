/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedSubspaceExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, with a new proof.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupSeparationLocal
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ClosedSubspaceApproximation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactSchemeTheoreticImageDense
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineClosedSubspaceExtension
public import Preliminaries.Categories.MorphismProperty.BaseChangeCommSquare
public import Preliminaries.Topology.Dimension.Codimension
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.BaseChange

/-!
# Extending a closed subspace of finite presentation from a quasi-compact open

Let `X` be a quasi-compact and quasi-separated algebraic space, and `U` and `V` quasi-compact open
subspaces.  A closed subspace `W ⊆ V` of finite presentation that does not meet `U` is the
restriction of a closed subspace of `X` of finite presentation that does not meet `U`: the closure
of `W` lies in one of finite presentation with the same restrictions to `U` and `V`.

## Main results

* `AlgebraicGeometry.Space.exists_closedSubspace_extension_disjoint`

## References

* [Stacks Project, Tag 0853](https://stacks.math.columbia.edu/tag/0853)
* [Stacks Project, Tag 086D](https://stacks.math.columbia.edu/tag/086D)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] pointTopology

/-- Let `W` be a closed subspace of an open subspace `V` of `X` whose inclusion is quasi-compact,
and `U` an open subspace that does not meet `W`.  Then `X` has a closed subspace whose restriction
to `V` is `W` and which does not meet `U`: the scheme-theoretic closure of `W`. -/
private theorem exists_closedSubspace_preimage_eq {X : AlgebraicSpaces B S hS}
    {U V : Subfunctor X.1} (hU : IsOpenSubspace B S hS U) (hV : IsOpenSubspace B S hS V)
    (hVqc : IsQuasiCompact B S hS V.ι)
    {W : Subfunctor V.toFunctor} (hW : IsClosedSubspace B S hS W)
    (hWU : Disjoint (subspacePointSet B S hS V.toFunctor (U.preimage V.ι))
      (subspacePointSet B S hS V.toFunctor W)) :
    ∃ C : ClosedSubspaces B S hS X.1, C.1.preimage V.ι = W ∧
      Disjoint (subspacePointSet B S hS X.1 U) (subspacePointSet B S hS X.1 C.1) := by
  have hι : IsEtale B S hS V.ι := isEtale_of_isOpenImmersion B S hS hV.2
  have hqc : IsQuasiCompact B S hS (W.ι ≫ V.ι) :=
    isQuasiCompact_comp B S hS hV.1 X.2 _ _ (isQuasiCompact_of_isClosedImmersion' B S hS hW.2) hVqc
  refine ⟨schemeTheoreticImage B S hS (W.ι ≫ V.ι) X.2, le_antisymm ?_ fun T x hx ↦ ?_, ?_⟩
  · refine (schemeTheoreticImageSubfunctor_pullback_snd_of_isEtale_of_isQuasiCompact' B S hS
      (W.ι ≫ V.ι) V.ι hW.1 X.2 hV.1 hqc hι).ge.trans
        (schemeTheoreticImageSubfunctor_le B S hS _ hW ?_)
    have h : pullback.snd (W.ι ≫ V.ι) V.ι = pullback.fst (W.ι ≫ V.ι) V.ι ≫ W.ι := by
      rw [← cancel_mono V.ι, ← pullback.condition, Category.assoc]
    rw [h]
    simpa only [Subfunctor.range_ι] using Subfunctor.range_comp_le (pullback.fst _ _) W.ι
  · exact range_le_schemeTheoreticImageSubfunctor B S hS (W.ι ≫ V.ι) T ⟨⟨x, hx⟩, rfl⟩
  · change Disjoint _ (Set.range (pointsMap B S hS _ (schemeTheoreticImageSubfunctor B S hS _).ι))
    rw [range_pointsMap_ι_schemeTheoreticImage_eq_closure_of_isQuasiCompact B S hS _ hW.1 X.2 hqc]
    refine Disjoint.closure_right (Set.disjoint_left.2 ?_)
      (isOpen_range_pointsMap_of_isOpenImmersion B S hS U.ι hU.2)
    rintro _ ⟨x, hx⟩ ⟨w, rfl⟩
    rw [pointsMap_comp_apply] at hx
    obtain ⟨y, -, hy⟩ := exists_points_of_isPullback B S hS
      (Subfunctor.isPullback_preimage V.ι U) x _ hx
    exact Set.disjoint_left.1 hWU ⟨y, hy⟩ ⟨w, rfl⟩

/-- Let `C` be a closed subspace of a quasi-compact and quasi-separated algebraic space whose
restriction to a quasi-compact open subspace `V` is of finite presentation.  Then `C` lies in a
closed subspace of finite presentation with the same restriction to `V`. -/
private theorem exists_isFinitePresentation_preimage_eq
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1) {V : Subfunctor X.1}
    (hV : IsOpenSubspace B S hS V) (hVqc : IsQuasiCompactSpace B S hS V.toFunctor)
    (C : ClosedSubspaces B S hS X.1) (hW : IsClosedSubspace B S hS (C.1.preimage V.ι))
    (hWf : IsFinitePresentation B S hS (C.1.preimage V.ι).ι) :
    ∃ T : ClosedSubspaces B S hS X.1, IsFinitePresentation B S hS T.1.ι ∧ C.1 ≤ T.1 ∧
      T.1.preimage V.ι = C.1.preimage V.ι := by
  obtain ⟨A, a, hA, hs, he⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS _ hV.1).1 hVqc
  have he' := presheaf_etale_of_isEtale B S hS he
  have hp := presheaf_etale_of_isEtale B S hS
    (isEtale_comp B S hS he (isEtale_of_isOpenImmersion B S hS hV.2))
  have h : idealPoints B S hS (chartKer B S hS X C (a ≫ V.ι)) =
      idealPoints B S hS ((BigFppfOver.toScheme B S hS).map (hW.2.rep.snd a)).ker := by
    rw [chartKer_eq, idealPoints_ker_rep_snd C.2.2, idealPoints_ker_rep_snd hW.2,
      Subfunctor.preimage_comp]
  have hker := le_antisymm (idealPoints_le_iff.1 h.ge) (idealPoints_le_iff.1 h.le)
  have hft : (chartKer B S hS X C (a ≫ V.ι)).IsFiniteType := hker ▸
    (isFinitePresentation_iff_fg_ker_of_surjectiveEtaleChart B S hS
      (Z := ⟨_, hW.1⟩) (X := ⟨_, hV.1⟩) (ObjectProperty.homMk (C.1.preimage V.ι).ι) hW.2 he' hs).1
        hWf
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj A) := hA
  obtain ⟨T, hT, hCT, hJ⟩ :=
    exists_isFinitePresentation_le_chartKer B S hS X hXqc hXqs C _ hp _ hft le_rfl
  refine ⟨T, hT, hCT, le_antisymm ?_ fun _ _ hx ↦ hCT _ hx⟩
  refine le_of_preimage_le_of_surjective_etale hV.1 hW.1.isSheaf hs he' ?_
  rwa [le_chartKer_iff, chartKer_eq, idealPoints_ker_rep_snd C.2.2, Subfunctor.preimage_comp,
    Subfunctor.preimage_comp] at hJ

/-- Let `C` be a closed subspace of a quasi-compact and quasi-separated algebraic space that does
not meet a quasi-compact open subspace `U`.  Then `C` lies in a closed subspace of finite
presentation that does not meet `U`. -/
private theorem exists_isFinitePresentation_disjoint
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1) {U : Subfunctor X.1}
    (hU : IsOpenSubspace B S hS U) (hUqc : IsQuasiCompactSpace B S hS U.toFunctor)
    (C : ClosedSubspaces B S hS X.1)
    (hC : Disjoint (subspacePointSet B S hS X.1 U) (subspacePointSet B S hS X.1 C.1)) :
    ∃ T : ClosedSubspaces B S hS X.1, IsFinitePresentation B S hS T.1.ι ∧ C.1 ≤ T.1 ∧
      Disjoint (subspacePointSet B S hS X.1 U) (subspacePointSet B S hS X.1 T.1) := by
  obtain ⟨A, a, hA, hs, he⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS _ hU.1).1 hUqc
  have hp := presheaf_etale_of_isEtale B S hS
    (isEtale_comp B S hS he (isEtale_of_isOpenImmersion B S hS hU.2))
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj A) := hA
  have hJ : ⊤ ≤ chartKer B S hS X C (a ≫ U.ι) := by
    refine ((Scheme.IdealSheafData.support_eq_bot_iff _).1 (eq_bot_iff.2 fun x hx ↦ ?_)).ge
    obtain ⟨w, rfl⟩ := surjective_pointsToScheme B S hS A x
    rw [← mem_subspacePointSet_iff_mem_support_chartKer, pointsMap_comp_apply] at hx
    exact Set.disjoint_left.1 hC ⟨_, rfl⟩ hx
  obtain ⟨T, hT, hCT, hJT⟩ :=
    exists_isFinitePresentation_le_chartKer B S hS X hXqc hXqs C _ hp ⊤
      (fun _ ↦ ⟨{1}, by simp⟩) hJ
  refine ⟨T, hT, hCT, Set.disjoint_left.2 ?_⟩
  rintro _ ⟨x, rfl⟩ hx
  obtain ⟨w, rfl⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS _ hU.1 A a).1 hs x
  rw [← pointsMap_comp_apply, mem_subspacePointSet_iff_mem_support_chartKer, top_le_iff.1 hJT] at hx
  exact hx

/-- Let `X` be a quasi-compact and quasi-separated algebraic space, `U` and `V` quasi-compact open
subspaces, and `W ⊆ V` a closed subspace of finite presentation that does not meet `U`.  Then there
is a closed subspace `Z ⊆ X` of finite presentation that does not meet `U` and with `Z ∩ V = W`. -/
theorem exists_closedSubspace_extension_disjoint
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (U V : Subfunctor X.1) (hU : IsOpenSubspace B S hS U) (hV : IsOpenSubspace B S hS V)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor)
    (hVqc : IsQuasiCompactSpace B S hS V.toFunctor)
    (W : Subfunctor V.toFunctor) (hW : IsClosedSubspace B S hS W)
    (hWfp : IsFinitePresentation B S hS W.ι)
    (hWU : Disjoint (subspacePointSet B S hS V.toFunctor (U.preimage V.ι))
      (subspacePointSet B S hS V.toFunctor W)) :
    ∃ Z : Subfunctor X.1, IsClosedSubspace B S hS Z ∧ IsFinitePresentation B S hS Z.ι ∧
      Disjoint (subspacePointSet B S hS X.1 U) (subspacePointSet B S hS X.1 Z) ∧
        Z.preimage V.ι = W := by
  obtain ⟨C, rfl, hCU⟩ := exists_closedSubspace_preimage_eq hU hV
    (isQuasiCompact_of_isQuasiCompactSpace B S hS X.2 hXqs hVqc V.ι) hW hWU
  obtain ⟨T₁, hT₁, hC₁, hV₁⟩ :=
    exists_isFinitePresentation_preimage_eq hXqc hXqs hV hVqc C hW hWfp
  obtain ⟨T₂, hT₂, hC₂, hU₂⟩ := exists_isFinitePresentation_disjoint hXqc hXqs hU hUqc C hCU
  have hT := inf_isClosedSubspace B S hS X.1 X.2 T₁ T₂
  refine ⟨T₁.1 ⊓ T₂.1, hT, isFinitePresentation_inf B S hS X.2 _ _ T₁.2 T₂.2 hT hT₁ hT₂,
    hU₂.mono_right ?_, le_antisymm (fun _ _ hx ↦ hV₁.le _ hx.1) fun _ _ hx ↦ ⟨hC₁ _ hx, hC₂ _ hx⟩⟩
  rintro _ ⟨x, rfl⟩
  refine ⟨pointsMap B S hS _ (Subfunctor.homOfLe (inf_le_right : T₁.1 ⊓ T₂.1 ≤ T₂.1)) x, ?_⟩
  rw [← pointsMap_comp_apply, Subfunctor.homOfLe_ι]

end AlgebraicGeometry.Space
