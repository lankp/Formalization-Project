/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/OpenBaseChangeComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import SchemeTheory.Descent.FlatBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.ProperRestriction
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.TorIndependentBaseChange
public import Preliminaries.Categories.Adjunction.RightAdjointBaseChangeUnitCounit

/-!
# The base change map of twisted inverse images along an open immersion

For a cartesian square of schemes

```
U --j'--> X
|         |
f'        f
v         v
V --j---> Y
```

with `j` an open immersion, there are the base change map `L(j')^* ∘ a ⟶ a' ∘ Lj^*`
([Stacks, Tag 0AA6]) and the restriction map `(j')^* ∘ a ⟶ a' ∘ j^*` ([Stacks, Tag 0A9L]).  They
agree under the isomorphisms `Lj^* ≅ j^*` and `L(j')^* ≅ (j')^*`.  So the first is invertible on
`D⁺_QCoh(𝒪_Y)` for `f` proper and `Y` Noetherian.

## Main results

* `DCAG.Duality.twistedInverseImagePushforwardBaseChange_eq_rightAdjointSquare`: the transformation
  `ξ : Rg'_* ∘ a' ⟶ a ∘ Rg_*` as `DCAG.CategoryTheory.BaseChange.rightAdjointSquare`.
* `DCAG.Duality.rightAdjointBaseChange_app_eq_twistedInverseImageRestrictionMap`: the comparison of
  the two maps.
* `DCAG.Duality.isIso_rightAdjointBaseChange_app_of_isOpenImmersion`: the base change map is
  invertible on `D⁺_QCoh(𝒪_Y)` for `f` proper and `Y` Noetherian.

## References

* [Stacks Project, Tag 0A9K](https://stacks.math.columbia.edu/tag/0A9K)
* [Stacks Project, Tag 0A9L](https://stacks.math.columbia.edu/tag/0A9L)
* [Stacks Project, Tag 0A9P](https://stacks.math.columbia.edu/tag/0A9P)
* [Stacks Project, Tag 0AA6](https://stacks.math.columbia.edu/tag/0AA6)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

section Square

variable {X' X Y' Y : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
  [CompactSpace X] [CompactSpace Y] [CompactSpace Y']
  [QuasiCompact g'] [QuasiSeparated g'] [QuasiCompact f] [QuasiSeparated f]
  [QuasiCompact f'] [QuasiSeparated f'] [QuasiCompact g] [QuasiSeparated g]
  [(quasiCoherentDerivedPushforward f
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).IsLeftAdjoint]
  [(quasiCoherentDerivedPushforward f'
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f')).IsLeftAdjoint]


/-- **The transformation `ξ : Rg'_* ∘ a' ⟶ a ∘ Rg_*`** ([Stacks, Tag 0A9K]) is
`DCAG.CategoryTheory.BaseChange.rightAdjointSquare` for the adjunctions `Lf^* ⊣ Rf_* ⊣ a` on
`D_QCoh` and the isomorphism of the composite derived pullbacks. -/
theorem twistedInverseImagePushforwardBaseChange_eq_rightAdjointSquare
    (sq : IsPullback g' f' f g) :
    twistedInverseImagePushforwardBaseChange g' f' f g
        (isQuasicoherent_homology_derivedPushforward_of_qcqs g')
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
        (isQuasicoherent_homology_derivedPushforward_of_qcqs g) sq =
      (DCAG.CategoryTheory.BaseChange.rightAdjointSquare
        (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
        (quasiCoherentDerivedAdjunction f' (isQuasicoherent_homology_derivedPullback' f')
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))
        (quasiCoherentDerivedAdjunction g (isQuasicoherent_homology_derivedPullback' g)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs g))
        (quasiCoherentDerivedAdjunction g' (isQuasicoherent_homology_derivedPullback' g')
          (isQuasicoherent_homology_derivedPushforward_of_qcqs g'))
        (quasiCoherentDerivedPullbackCompIso f' g)
        (quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr sq.w)
        (twistedInverseImageAdjunction f (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
        (twistedInverseImageAdjunction f'
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))) :=
  congrArg (fun γ ↦ (mateEquiv (twistedInverseImageAdjunction f'
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))
    (twistedInverseImageAdjunction f (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
      (TwoSquare.mk _ _ _ _ γ)))
    (quasiCoherentDerivedPushforwardSquareIso_hom_eq g' f' f g _ _ _ _ sq.w)


/-- The transformation `ξ` of a cartesian square along an open immersion is invertible, for `ξ` as
`DCAG.CategoryTheory.BaseChange.rightAdjointSquare`. -/
theorem isIso_rightAdjointSquare_of_isOpenImmersion [IsOpenImmersion g]
    (sq : IsPullback g' f' f g) :
    IsIso (DCAG.CategoryTheory.BaseChange.rightAdjointSquare
        (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
        (quasiCoherentDerivedAdjunction f' (isQuasicoherent_homology_derivedPullback' f')
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))
        (quasiCoherentDerivedAdjunction g (isQuasicoherent_homology_derivedPullback' g)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs g))
        (quasiCoherentDerivedAdjunction g' (isQuasicoherent_homology_derivedPullback' g')
          (isQuasicoherent_homology_derivedPushforward_of_qcqs g'))
        (quasiCoherentDerivedPullbackCompIso f' g)
        (quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr sq.w)
        (twistedInverseImageAdjunction f (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
        (twistedInverseImageAdjunction f'
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))) := by
  have : IsOpenImmersion g' := MorphismProperty.of_isPullback sq.flip inferInstance
  rw [← twistedInverseImagePushforwardBaseChange_eq_rightAdjointSquare]
  exact isIso_twistedInverseImagePushforwardBaseChange_of_isOpenImmersion g' f' f g _ _ _ _ sq


/-- **The base change map `Rf_* ⋙ Lg^* ⟶ L(g')^* ⋙ Rf'_*` along an open immersion is invertible.**
-/
theorem isIso_twoSquare_of_isOpenImmersion [IsOpenImmersion g] (sq : IsPullback g' f' f g) :
    IsIso (DCAG.CategoryTheory.BaseChange.twoSquare
        (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
        (quasiCoherentDerivedAdjunction f' (isQuasicoherent_homology_derivedPullback' f')
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))
        (quasiCoherentDerivedPullbackCompIso f' g)
        (quasiCoherentDerivedPullbackCompIso g' f ≪≫
          quasiCoherentDerivedPullbackCongr sq.w)) := by
  have h := isIso_rightAdjointSquare_of_isOpenImmersion g' f' f g sq
  rw [DCAG.CategoryTheory.BaseChange.rightAdjointSquare_natTrans_eq] at h
  exact conjugateEquiv_of_iso (adj₁ := (quasiCoherentDerivedAdjunction g'
      (isQuasicoherent_homology_derivedPullback' g')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs g')).comp
      (twistedInverseImageAdjunction f' (isQuasicoherent_homology_derivedPushforward_of_qcqs f')))
    (adj₂ := (twistedInverseImageAdjunction f
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).comp
      (quasiCoherentDerivedAdjunction g (isQuasicoherent_homology_derivedPullback' g)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs g))) _

end Square

section Generic

variable {U X V Y : Scheme.{u}} (j' : U ⟶ X) (f' : U ⟶ V) (f : X ⟶ Y) (j : V ⟶ Y)
  [IsOpenImmersion j] [CompactSpace U] [QuasiSeparatedSpace U] [CompactSpace X]
  [QuasiSeparatedSpace X] [CompactSpace V] [QuasiSeparatedSpace V] [CompactSpace Y]
  [QuasiSeparatedSpace Y]

/-- Equal invertible transformations have inverses with equal mates. -/
private lemma mateEquiv_symm_inv_congr {C D E F : Type*} [Category C] [Category D] [Category E]
    [Category F] {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) {x y : H ⋙ R₂ ⟶ R₁ ⋙ G} (h : x = y) [IsIso x] [IsIso y]
    (K : C) :
    ((mateEquiv adj₁ adj₂).symm (TwoSquare.mk _ _ _ _ (inv x))).app K =
      ((mateEquiv adj₁ adj₂).symm (TwoSquare.mk _ _ _ _ (inv y))).app K := by
  subst h
  rfl

/-- The restriction map `(j')^*a(K) ⟶ a'(j^*K)` is the mate of `ξ⁻¹` for the adjunctions
`j^* ⊣ Rj_*` and `(j')^* ⊣ Rj'_*`. -/
private lemma twistedInverseImageRestrictionMap_app_eq_mateEquiv_symm
    (sq : IsPullback j' f' f j) (K : quasiCoherentDerivedCategory Y) :
    haveI : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
    haveI := isIso_twistedInverseImagePushforwardBaseChange_of_isOpenImmersion j' f' f j
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j) sq
    (OpenImmersion.twistedInverseImageRestrictionMap j' f' f j
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j)
      (OpenImmersion.isQuasicoherent_homology_derivedRestrict j)
      (OpenImmersion.isQuasicoherent_homology_derivedRestrict j') sq).app K =
      ((mateEquiv (OpenImmersion.quasiCoherentDerivedRestrictAdjunction j
        (OpenImmersion.isQuasicoherent_homology_derivedRestrict j)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs j))
      (OpenImmersion.quasiCoherentDerivedRestrictAdjunction j'
        (OpenImmersion.isQuasicoherent_homology_derivedRestrict j')
        (isQuasicoherent_homology_derivedPushforward_of_qcqs j'))).symm
      (TwoSquare.mk _ _ _ _ (inv (twistedInverseImagePushforwardBaseChange j' f' f j
        (isQuasicoherent_homology_derivedPushforward_of_qcqs j')
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
        (isQuasicoherent_homology_derivedPushforward_of_qcqs j) sq)))).app K := by
  simp [OpenImmersion.twistedInverseImageRestrictionMap, mateEquiv]

/-- **The base change map along an open immersion is the restriction map.** The map
`L(j')^*a(K) ⟶ a'(Lj^*K)` is the map `(j')^*a(K) ⟶ a'(j^*K)` ([Stacks, Tag 0A9L]) composed with the
isomorphisms `L(j')^* ≅ (j')^*` and `j^* ≅ Lj^*` of left adjoints. -/
theorem rightAdjointBaseChange_app_eq_twistedInverseImageRestrictionMap
    (sq : IsPullback j' f' f j) (K : quasiCoherentDerivedCategory Y) :
    haveI : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
    haveI := isIso_rightAdjointSquare_of_isOpenImmersion j' f' f j sq
    haveI := isIso_twistedInverseImagePushforwardBaseChange_of_isOpenImmersion j' f' f j
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j) sq
    (DCAG.CategoryTheory.BaseChange.rightAdjointBaseChange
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
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))).app K =
      (Adjunction.leftAdjointUniq
          (quasiCoherentDerivedAdjunction j' (isQuasicoherent_homology_derivedPullback' j')
            (isQuasicoherent_homology_derivedPushforward_of_qcqs j'))
          (OpenImmersion.quasiCoherentDerivedRestrictAdjunction j'
            (OpenImmersion.isQuasicoherent_homology_derivedRestrict j')
            (isQuasicoherent_homology_derivedPushforward_of_qcqs j'))).hom.app
          ((twistedInverseImage f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj K) ≫
        (OpenImmersion.twistedInverseImageRestrictionMap j' f' f j
          (isQuasicoherent_homology_derivedPushforward_of_qcqs j')
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
          (isQuasicoherent_homology_derivedPushforward_of_qcqs j)
          (OpenImmersion.isQuasicoherent_homology_derivedRestrict j)
          (OpenImmersion.isQuasicoherent_homology_derivedRestrict j') sq).app K ≫
        (twistedInverseImage f' (isQuasicoherent_homology_derivedPushforward_of_qcqs f')).map
          ((Adjunction.leftAdjointUniq
            (OpenImmersion.quasiCoherentDerivedRestrictAdjunction j
              (OpenImmersion.isQuasicoherent_homology_derivedRestrict j)
              (isQuasicoherent_homology_derivedPushforward_of_qcqs j))
            (quasiCoherentDerivedAdjunction j (isQuasicoherent_homology_derivedPullback' j)
              (isQuasicoherent_homology_derivedPushforward_of_qcqs j))).hom.app K) := by
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
  have := isIso_rightAdjointSquare_of_isOpenImmersion j' f' f j sq
  have := isIso_twistedInverseImagePushforwardBaseChange_of_isOpenImmersion j' f' f j
    (isQuasicoherent_homology_derivedPushforward_of_qcqs j')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs j) sq
  have hξ := twistedInverseImagePushforwardBaseChange_eq_rightAdjointSquare j' f' f j sq
  rw [DCAG.CategoryTheory.BaseChange.rightAdjointBaseChange,
    DCAG.CategoryTheory.BaseChange.mateEquiv_symm_app_leftAdjointUniq _ _ _ _ _ K,
    mateEquiv_symm_inv_congr _ _ hξ.symm K,
    ← twistedInverseImageRestrictionMap_app_eq_mateEquiv_symm j' f' f j sq K]

/-- **The base change map `L(j')^* ∘ a ⟶ a' ∘ Lj^*` along an open immersion is invertible at `K` if
the restriction map `(j')^*a(K) ⟶ a'(j^*K)` is.** -/
theorem isIso_rightAdjointBaseChange_app_of_isIso_twistedInverseImageRestrictionMap
    (sq : IsPullback j' f' f j) (K : quasiCoherentDerivedCategory Y) :
    haveI : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
    IsIso ((OpenImmersion.twistedInverseImageRestrictionMap j' f' f j
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j)
      (OpenImmersion.isQuasicoherent_homology_derivedRestrict j)
      (OpenImmersion.isQuasicoherent_homology_derivedRestrict j') sq).app K) →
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
  intro hγ
  rw [rightAdjointBaseChange_app_eq_twistedInverseImageRestrictionMap j' f' f j sq K]
  infer_instance

end Generic

section Proper

variable {U X V Y : Scheme.{u}} (j' : U ⟶ X) (f' : U ⟶ V) (f : X ⟶ Y) (j : V ⟶ Y)
  [IsOpenImmersion j] [IsNoetherian Y] [IsProper f]

/-- **The base change map along an open immersion is invertible on `D⁺_QCoh`** ([Stacks, Tag 0A9P]):
for `Y` Noetherian, `f` proper and `j` an open immersion, the map `L(j')^*a(K) ⟶ a'(Lj^*K)` is
invertible for every `K ∈ D⁺_QCoh(𝒪_Y)`. -/
theorem isIso_rightAdjointBaseChange_app_of_isOpenImmersion (sq : IsPullback j' f' f j)
    (K : quasiCoherentDerivedCategory Y) (hK : DerivedCategoryB.IsBoundedBelow K.obj) :
    haveI : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
    haveI := isNoetherian_of_isProper f
    haveI : IsProper f' := MorphismProperty.of_isPullback sq inferInstance
    haveI := isNoetherian_of_isOpenImmersion j
    haveI := isNoetherian_of_isProper f'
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
  have := isNoetherian_of_isProper f
  have : IsProper f' := MorphismProperty.of_isPullback sq inferInstance
  have := isNoetherian_of_isOpenImmersion j
  have := isNoetherian_of_isProper f'
  exact isIso_rightAdjointBaseChange_app_of_isIso_twistedInverseImageRestrictionMap j' f' f j sq K
    (isIso_twistedInverseImageRestrictionMap_app_of_isProper j' f' f j sq K hK)

end Proper

end DCAG.Duality

end
