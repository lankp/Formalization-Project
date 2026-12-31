/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ClosedImmersionFinitePresentationLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupSeparationLocal
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ClosedSubspaceApproximation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ClosedSubspaceApproximation

/-!
# Closed immersions into a quasi-compact quasi-separated space as limits

Let `f : X ⟶ Y` be a closed immersion of algebraic spaces over `S` with `Y` quasi-compact and
quasi-separated. Then `X` is a directed limit of closed subspaces `X_i` of `Y` of finite
presentation over `Y`, and the transition morphisms are closed immersions.

## Main results

* `AlgebraicGeometry.Space.hasClosedSubspaceApproximation_of_isQuasiCompactSpace`: let `Y` be a
  quasi-compact and quasi-separated algebraic space over `S` and let `X ⊆ Y` be a closed subspace.
  Then there are a directed index with a chosen element and an antitone family of closed subspaces
  of `Y` containing `X`, each of finite presentation over `Y`, whose inclusions exhibit `X` as their
  inverse limit.
* `AlgebraicGeometry.Space.exists_isLimit_closedSubspaces_of_isClosedImmersion`: let `S` be a scheme
  and let `f : X ⟶ Y` be a closed immersion of algebraic spaces over `S`, with `Y` quasi-compact and
  quasi-separated. Then `X` is a directed limit `X = lim X_i`: there are a nonempty directed index
  set and an inverse system of closed subspaces `X_i ⊆ Y` whose transition morphisms are closed
  immersions and whose inclusions `X_i ⟶ Y` are closed immersions of finite presentation, together
  with a limiting cone with vertex `X` whose legs `X ⟶ X_i` compose with the inclusions to `f`.

## References

* [Stacks Project, Tag 0A0U](https://stacks.math.columbia.edu/tag/0A0U)
* [Stacks Project, Tag 0829](https://stacks.math.columbia.edu/tag/0829)
* [Stacks Project, Tag 01PG](https://stacks.math.columbia.edu/tag/01PG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The intersection of a finite nonempty family of closed subspaces of finite presentation is a
closed subspace of finite presentation. -/
theorem isClosedSubspace_and_isFinitePresentation_inf' (Y : AlgebraicSpaces B S hS) {G : Type*}
    (T : G → ClosedSubspaces B S hS Y.1) (hT : ∀ g, IsFinitePresentation B S hS (T g).1.ι)
    (F : Finset G) (hF : F.Nonempty) :
    IsClosedSubspace B S hS (F.inf' hF fun g ↦ (T g).1) ∧
      IsFinitePresentation B S hS (F.inf' hF fun g ↦ (T g).1).ι :=
  Finset.inf'_induction hF (fun g ↦ (T g).1)
    (p := fun Z ↦ IsClosedSubspace B S hS Z ∧ IsFinitePresentation B S hS Z.ι)
    (fun Z₁ h₁ Z₂ h₂ ↦
      have := inf_isClosedSubspace B S hS Y.1 Y.2 ⟨Z₁, h₁.1⟩ ⟨Z₂, h₂.1⟩
      ⟨this, isFinitePresentation_inf B S hS Y.2 Z₁ Z₂ h₁.1 h₂.1 this h₁.2 h₂.2⟩)
    fun g _ ↦ ⟨(T g).2, hT g⟩

/-- Let `Y` be quasi-compact and quasi-separated, `φ` an affine étale chart of `Y` and `X ⊆ Y` a
closed subspace. The ideal of `X` on the chart is the supremum of the ideals of closed subspaces of
finite presentation containing `X`. -/
private theorem exists_family_isFinitePresentation_chartKer_le_iSup (Y : AlgebraicSpaces B S hS)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)
    (X : ClosedSubspaces B S hS Y.1) {V : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] (φ : yoneda.obj V ⟶ Y.1)
    (hφ : IsEtale B S hS φ) :
    ∃ (G : Type u) (_ : Nonempty G) (T : G → ClosedSubspaces B S hS Y.1),
      (∀ g, IsFinitePresentation B S hS (T g).1.ι) ∧ (∀ g, X.1 ≤ (T g).1) ∧
        chartKer B S hS Y X φ ≤ ⨆ g, chartKer B S hS Y (T g) φ := by
  let G := {J : ((BigFppfOver.toScheme B S hS).obj V).IdealSheafData //
    J.IsFiniteType ∧ J ≤ chartKer B S hS Y X φ}
  choose T hTfp hXT hgT using fun g : G ↦ exists_isFinitePresentation_le_chartKer B S hS Y
    hYqc hYqs X φ ((isEtale_iff_presheaf_of_yoneda B S hS φ).1 hφ) g.1 g.2.1 g.2.2
  refine ⟨G, ⟨⟨⊥, DCAG.FiniteTypeIdealSheaf.isFiniteType_bot, bot_le⟩⟩, T, hTfp, hXT, ?_⟩
  rw [← DCAG.FiniteTypeIdealSheaf.iSup_isFiniteType_eq (chartKer B S hS Y X φ)]
  exact iSup_le fun g ↦ le_iSup_of_le g (hgT g)

/-- Let `Y` be a quasi-compact and quasi-separated algebraic space over `S` and let `X ⊆ Y` be a
closed subspace. Then there are a directed index with a chosen element and an antitone family of
closed subspaces of `Y` containing `X`, each of finite presentation over `Y`, whose inclusions
exhibit `X` as their inverse limit. -/
theorem hasClosedSubspaceApproximation_of_isQuasiCompactSpace (Y : AlgebraicSpaces B S hS)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)
    (X : ClosedSubspaces B S hS Y.1) :
    HasClosedSubspaceApproximation B S hS Y X := by
  classical
  obtain ⟨V, φ, hVaff, hφs, hφe⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS Y.1 Y.2).1 hYqc
  have he := (isEtale_iff_presheaf_of_yoneda B S hS φ).1 hφe
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj V) := hVaff
  let U : SmallEtale B S hS Y.1 := chartOfSurjectiveEtale B S hS Y he
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) := hVaff
  obtain ⟨G, ⟨g₀⟩, T, hTfp, hXT, hsupT⟩ :=
    exists_family_isFinitePresentation_chartKer_le_iSup B S hS Y hYqc hYqs X φ hφe
  have hfin (F : Finset G) := isClosedSubspace_and_isFinitePresentation_inf' B S hS Y T hTfp
    (insert g₀ F) (Finset.insert_nonempty _ _)
  let Z (F : Finset G) : ClosedSubspaces B S hS Y.1 := ⟨_, (hfin F).1⟩
  have hanti : ∀ ⦃F F' : Finset G⦄, F ≤ F' → (Z F').1 ≤ (Z F).1 := fun F F' h ↦
    Finset.inf'_mono _ (Finset.insert_subset_insert g₀ h) (Finset.insert_nonempty _ _)
  have hle (F : Finset G) : X.1 ≤ (Z F).1 :=
    Finset.le_inf' (Finset.insert_nonempty _ _) _ fun g _ ↦ hXT g
  have hsup : etaleChartKer B S hS Y X U ≤ ⨆ F, etaleChartKer B S hS Y (Z F) U :=
    hsupT.trans (iSup_le fun g ↦ le_iSup_of_le {g} ((le_chartKer_iff B S hS Y (Z {g}) φ _).2
      (le_trans (fun W x hx ↦ Finset.inf'_le (fun g ↦ (T g).1)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self g)) _ hx)
          ((le_chartKer_iff B S hS Y (T g) φ _).1 le_rfl))))
  exact ⟨{ index := Finset G
           point := ∅
           stage := Z
           stage_antitone := hanti
           le_stage := hle
           stage_isFinitePresentation := fun F ↦ (hfin F).2
           isLimit := isLimitClosedSubspaceCone B S hS ∅ (fun F ↦ (Z F).1) hanti X.1 hle
             (iInf_le_of_etaleChartKer_le_iSup_of_chart B S hS Y Z X U hφs hsup) }⟩

/-- Let `S` be a scheme and let `f : X ⟶ Y` be a closed immersion of algebraic spaces over `S`, with
`Y` quasi-compact and quasi-separated. Then `X` is a directed limit `X = lim X_i`: there are a
nonempty directed index set and an inverse system of closed subspaces `X_i ⊆ Y` whose transition
morphisms are closed immersions and whose inclusions `X_i ⟶ Y` are closed immersions of finite
presentation, together with a limiting cone with vertex `X` whose legs `X ⟶ X_i` compose with the
inclusions to `f`. -/
@[stacks 0A0U]
theorem exists_isLimit_closedSubspaces_of_isClosedImmersion (Y : AlgebraicSpaces B S hS)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y.1)
    (hf : IsClosedImmersion B S hS f) :
    ∃ (I : Type u) (_ : Preorder I) (_ : IsDirected I (· ≤ ·)) (_ : Nonempty I)
      (Z : I → ClosedSubspaces B S hS Y.1) (hZ : ∀ ⦃i j : I⦄, i ≤ j → (Z j).1 ≤ (Z i).1)
      (hle : ∀ i, Subfunctor.range f ≤ (Z i).1),
      (∀ ⦃i j : Iᵒᵖ⦄ (g : i ⟶ j), IsClosedImmersion B S hS
        ((closedSubspaceDiagram B S hS (fun i ↦ (Z i).1) hZ).map g)) ∧
      (∀ i, IsClosedImmersion B S hS (Z i).1.ι ∧ IsFinitePresentation B S hS (Z i).1.ι) ∧
      (∀ i, ((closedSubspaceCone B S hS (fun i ↦ (Z i).1) hZ (Subfunctor.range f) hle).extend
        (Subfunctor.toRange f)).π.app (op i) ≫ (Z i).1.ι = f) ∧
      Nonempty (IsLimit ((closedSubspaceCone B S hS (fun i ↦ (Z i).1) hZ (Subfunctor.range f)
        hle).extend (Subfunctor.toRange f))) := by
  have : Mono f := mono_of_isClosedImmersion B S hS f hf
  let C : ClosedSubspaces B S hS Y.1 :=
    ⟨Subfunctor.range f, isClosedSubspace_range_of_isClosedImmersion B S hS f hX hf⟩
  obtain ⟨A⟩ := hasClosedSubspaceApproximation_of_isQuasiCompactSpace B S hS Y hYqc hYqs C
  let := A.indexPreorder
  have := A.indexDirected
  refine ⟨A.index, A.indexPreorder, A.indexDirected, ⟨A.point⟩, A.stage, A.stage_antitone,
    A.le_stage, fun i j g ↦ isClosedImmersion_closedSubspaceDiagram_map B S hS A.stage
      A.stage_antitone g, fun i ↦ ⟨(A.stage i).2.2, A.stage_isFinitePresentation i⟩,
    fun i ↦ ?_, ⟨IsLimit.ofIsoLimit A.isLimit
      (Cone.extendIso (closedSubspaceCone B S hS (fun i ↦ (A.stage i).1) A.stage_antitone C.1
        A.le_stage) (asIso (Subfunctor.toRange f)).symm)⟩⟩
  change (Subfunctor.toRange f ≫ Subfunctor.homOfLe (A.le_stage i)) ≫ (A.stage i).1.ι = f
  rw [Category.assoc, Subfunctor.homOfLe_ι, Subfunctor.toRange_ι]

end AlgebraicGeometry.Space

end
