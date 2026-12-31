/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/ProperFlatSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.RightAdjointDirectSumsFlat
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.OpenBaseChangeComparison

/-!
# Unbounded objects and the twisted inverse image of a proper flat morphism

Let `Y` be quasi-compact and quasi-separated, `f : X ⟶ Y` proper, flat and of finite presentation,
and `j : V ⟶ Y` a quasi-compact open immersion with base change `j' : U ⟶ X`.  The map
`(j')^* ∘ a ⟶ a' ∘ j^*` ([Stacks, Tag 0A9L]) is invertible on all of `D_QCoh(𝒪_Y)`
([Stacks, Tag 0E4J], part (2)), and so is the base change map `L(j')^* ∘ a ⟶ a' ∘ Lj^*`
([Stacks, Tag 0AA6]).

## Main results

* `DCAG.Duality.isIso_twistedInverseImageRestrictionMap_app_of_flat_of_unbounded`: the first map is
  invertible.
* `DCAG.Duality.isIso_rightAdjointBaseChange_app_of_isOpenImmersion_of_flat`: the second map is
  invertible.

## References

* [Stacks Project, Tag 0A9L](https://stacks.math.columbia.edu/tag/0A9L)
* [Stacks Project, Tag 0AA6](https://stacks.math.columbia.edu/tag/0AA6)
* [Stacks Project, Tag 0E4J](https://stacks.math.columbia.edu/tag/0E4J)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

open OpenImmersion

variable {U X V Y : Scheme.{u}} (j' : U ⟶ X) (f' : U ⟶ V) (f : X ⟶ Y) (j : V ⟶ Y)
  [IsOpenImmersion j] [CompactSpace Y] [QuasiSeparatedSpace Y] [IsProper f] [Flat f]
  [LocallyOfFinitePresentation f] [AlgebraicGeometry.QuasiCompact j]

/-- **Restriction of the twisted inverse image of a proper flat morphism, for unbounded objects**
([Stacks, Tag 0E4J], part (2)).  Let `Y` be quasi-compact and quasi-separated, `f : X ⟶ Y` proper,
flat and of finite presentation, and `j : V ⟶ Y` a quasi-compact open immersion with base change
`j' : U ⟶ X`.  The map `(j')^* ∘ a ⟶ a' ∘ j^*` ([Stacks, Tag 0A9L]) is invertible on `D_QCoh(𝒪_Y)`.
-/
@[stacks 0E4J "part (2)"]
theorem isIso_twistedInverseImageRestrictionMap_app_of_flat_of_unbounded
    (sq : IsPullback j' f' f j) (K : quasiCoherentDerivedCategory Y) :
    haveI : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
    haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
    haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace j
    haveI : CompactSpace U := compactSpace_of_isPullback sq
    haveI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
    haveI : QuasiSeparatedSpace V := j.isOpenEmbedding.quasiSeparatedSpace
    haveI : QuasiSeparatedSpace U := j'.isOpenEmbedding.quasiSeparatedSpace
    IsIso ((twistedInverseImageRestrictionMap j' f' f j
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j)
      (isQuasicoherent_homology_derivedRestrict j) (isQuasicoherent_homology_derivedRestrict j')
      sq).app K) := by
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace j
  have : CompactSpace U := compactSpace_of_isPullback sq
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : QuasiSeparatedSpace V := j.isOpenEmbedding.quasiSeparatedSpace
  have : QuasiSeparatedSpace U := j'.isOpenEmbedding.quasiSeparatedSpace
  exact (isIso_twistedInverseImageRestrictionMap_iff j' f' f j sq).2.2
    (fun J ↦ preservesColimitsOfShape_rightAdjoint_quasiCoherentDerivedPushforward_of_flat f
      (twistedInverseImageAdjunction f _) J)
    (fun K hK ↦ isIso_twistedInverseImageRestrictionMap_app_of_flat j' f' f j sq K hK) K

/-- **The base change map `L(j')^* ∘ a ⟶ a' ∘ Lj^*` ([Stacks, Tag 0AA6]) along a quasi-compact open
immersion is invertible on `D_QCoh(𝒪_Y)`** for `f` proper, flat and of finite presentation and `Y`
quasi-compact and quasi-separated. -/
theorem isIso_rightAdjointBaseChange_app_of_isOpenImmersion_of_flat (sq : IsPullback j' f' f j)
    (K : quasiCoherentDerivedCategory Y) :
    haveI : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
    haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
    haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace j
    haveI : CompactSpace U := compactSpace_of_isPullback sq
    haveI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
    haveI : QuasiSeparatedSpace V := j.isOpenEmbedding.quasiSeparatedSpace
    haveI : QuasiSeparatedSpace U := j'.isOpenEmbedding.quasiSeparatedSpace
    haveI := isIso_rightAdjointSquare_of_isOpenImmersion j' f' f j sq
    IsIso ((DCAG.CategoryTheory.BaseChange.rightAdjointBaseChange
        (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
        (quasiCoherentDerivedAdjunction f' (isQuasicoherent_homology_derivedPullback' f')
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))
        (quasiCoherentDerivedAdjunction j (isQuasicoherent_homology_derivedPullback' j)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs j))
        (quasiCoherentDerivedAdjunction j' (isQuasicoherent_homology_derivedPullback' j')
          (isQuasicoherent_homology_derivedPushforward_of_qcqs j'))
        (quasiCoherentDerivedPullbackCompIso f' j)
        (quasiCoherentDerivedPullbackCompIso j' f ≪≫ quasiCoherentDerivedPullbackCongr sq.w)
        (twistedInverseImageAdjunction f (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
        (twistedInverseImageAdjunction f'
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))).app K) := by
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace j
  have : CompactSpace U := compactSpace_of_isPullback sq
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : QuasiSeparatedSpace V := j.isOpenEmbedding.quasiSeparatedSpace
  have : QuasiSeparatedSpace U := j'.isOpenEmbedding.quasiSeparatedSpace
  exact isIso_rightAdjointBaseChange_app_of_isIso_twistedInverseImageRestrictionMap j' f' f j sq K
    (isIso_twistedInverseImageRestrictionMap_app_of_flat_of_unbounded j' f' f j sq K)

/-- **Vanishing of the restriction of a complex to an open is a condition on stalks of its
cohomology sheaves**: `E|_U = 0` exactly when every cohomology sheaf of `E` has vanishing stalks
at the points of `U`. -/
theorem isZero_derivedRestrict_iff_forall_isZero_stalk {Z : Scheme.{u}} (W : Z.Opens)
    (E : DerivedCategory Z.Modules) :
    IsZero ((derivedRestrict W.ι).obj E) ↔
      ∀ (n : ℤ), ∀ z ∈ W,
        IsZero (((DerivedCategory.homologyFunctor Z.Modules n).obj E).presheaf.stalk z) := by
  rw [DerivedCategory.isZero_iff_forall_isZero_homology]
  refine forall_congr' fun n => ?_
  have e := ((Scheme.Modules.restrictFunctor W.ι).mapDerivedCategoryHomologyIso n).app E
  rw [← Scheme.Modules.isZero_restrict_iff_forall_isZero_stalk]
  exact ⟨fun h => h.of_iso e.symm, fun h => h.of_iso e⟩

end DCAG.Duality
