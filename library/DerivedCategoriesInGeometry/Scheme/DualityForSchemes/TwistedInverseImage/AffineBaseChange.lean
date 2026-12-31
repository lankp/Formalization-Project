/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/AffineBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullbackBraided
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.ProjectionFormulaQuasiCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.OpenBaseChangeComparison
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.TorIndependentBaseChangeIsIso
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.CompositionMonoidal
public import Preliminaries.Categories.Adjunction.PushedForwardMonoidalBaseChange

/-!
# The base change map of the twisted inverse image along an affine morphism

For a cartesian square of quasi-compact and quasi-separated schemes

```
X' --g'--> X
|          |
f'         f
v          v
Y' --g---> Y
```

with `g` affine and `f`, `g` Tor independent, the base change map `L(g')^*a(K) ⟶ a'(Lg^*K)` of
[Stacks, Tag 0AA6] is invertible if the comparison map `Lf^*J ⊗ᴸ a(K) ⟶ a(J ⊗ᴸ K)` of
[Stacks, Tag 0A9S] is, for `J = Rg_*𝒪_{Y'}`.

## Main results

* `DCAG.Duality.twistedInverseImageBaseChangeMap_eq_rightAdjointBaseChange`: the base change map as
  `DCAG.CategoryTheory.BaseChange.rightAdjointBaseChange`.
* `DCAG.Duality.isIso_twistedInverseImageBaseChangeMap_app_of_isIso_compareWithPullbackTensor`: the
  base change map is invertible at `K` if the comparison map at `J = Rg_*𝒪_{Y'}` is.

## References

* [Stacks Project, Tag 0A9S](https://stacks.math.columbia.edu/tag/0A9S)
* [Stacks Project, Tag 0AA6](https://stacks.math.columbia.edu/tag/0AA6)
* [Stacks Project, Tag 0AA8](https://stacks.math.columbia.edu/tag/0AA8)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace DCAG.Duality


section Reduction

variable {X' X Y' Y : Scheme.{u}} [CompactSpace X'] [QuasiSeparatedSpace X'] [CompactSpace X]
  [QuasiSeparatedSpace X] [CompactSpace Y'] [QuasiSeparatedSpace Y'] [CompactSpace Y]
  [QuasiSeparatedSpace Y] {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}



/-- **The base change map `L(g')^* ∘ a ⟶ a' ∘ Lg^*` of [Stacks, Tag 0AA6]** is
`DCAG.CategoryTheory.BaseChange.rightAdjointBaseChange` for the adjunctions `Lf^* ⊣ Rf_* ⊣ a` on
`D_QCoh`. -/
theorem twistedInverseImageBaseChangeMap_eq_rightAdjointBaseChange (sq : IsPullback g' f' f g)
    [IsIso (twistedInverseImagePushforwardBaseChange g' f' f g
      (isQuasicoherent_homology_derivedPushforward_of_qcqs g')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs g) sq)]
    [IsIso (DCAG.CategoryTheory.BaseChange.rightAdjointSquare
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
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f')))] :
    twistedInverseImageBaseChangeMap g' f' f g
        (isQuasicoherent_homology_derivedPushforward_of_qcqs g')
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
        (isQuasicoherent_homology_derivedPushforward_of_qcqs g)
        sq =
      (DCAG.CategoryTheory.BaseChange.rightAdjointBaseChange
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
  have hinv := IsIso.inv_eq_inv.2
    (twistedInverseImagePushforwardBaseChange_eq_rightAdjointSquare g' f' f g sq)
  ext K
  simp only [twistedInverseImageBaseChangeMap,
    DCAG.CategoryTheory.BaseChange.rightAdjointBaseChange, mateEquiv, Equiv.coe_fn_symm_mk,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.leftUnitor_inv_app,
    Functor.rightUnitor_hom_app, Functor.comp_obj, Functor.id_obj, Category.id_comp,
    Category.comp_id, hinv]
  simp only [Functor.comp_map, CategoryTheory.Functor.map_id, Category.id_comp]

omit [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y] in
/-- The map `Lf^*H ⊗ᴸ a(K) ⟶ a(H ⊗ᴸ K)` of [Stacks, Tag 0A9S] is
`DCAG.CategoryTheory.BaseChange.rightAdjointTensorComparison` for the swapped derived tensor
products. -/
theorem rightAdjointTensorComparison_eq_compareWithPullbackTensor
    (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
    (α : quasiCoherentDerivedTensorSwap Y ⋙ quasiCoherentDerivedPullback' f ⟶
      (quasiCoherentDerivedPullback' f).prod (quasiCoherentDerivedPullback' f) ⋙
        quasiCoherentDerivedTensorSwap X)
    [∀ (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y),
      IsIso (projectionFormulaMap f hpush α E K)]
    {a : quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X}
    (adj : quasiCoherentDerivedPushforward f hpush ⊣ a) (K H : quasiCoherentDerivedCategory Y) :
    haveI : IsIso (adjunctionTensorMap
        (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f) hpush)
        (quasiCoherentDerivedTensorSwap Y) (quasiCoherentDerivedTensorSwap X) α (a.obj K) H) :=
      inferInstanceAs (IsIso (projectionFormulaMap f hpush α (a.obj K) H))
    DCAG.CategoryTheory.BaseChange.rightAdjointTensorComparison
        (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f) hpush) adj
        (quasiCoherentDerivedTensorSwap Y) (quasiCoherentDerivedTensorSwap X) α K H =
      compareWithPullbackTensor f hpush α adj H K := by
  unfold DCAG.CategoryTheory.BaseChange.rightAdjointTensorComparison compareWithPullbackTensor
  congr 2
  change ((quasiCoherentDerivedTensor Y).map (𝟙 H)).app _ ≫
    ((quasiCoherentDerivedTensor Y).obj H).map (adj.counit.app K) = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]

/-- The adjunction `Lf^* ⊣ Rf_*` on `D_QCoh`. -/
private abbrev qcqsAdjunction (f : X ⟶ Y) :
    quasiCoherentDerivedPullback' f ⊣ quasiCoherentDerivedPushforward f
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f) :=
  quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f)

omit [CompactSpace X] [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y] in
/-- For `f` affine, `Rf_*` reflects isomorphisms on `D_QCoh`. -/
private theorem isIso_of_isIso_quasiCoherentDerivedPushforward_map (f : X ⟶ Y) [IsAffineHom f]
    {E F : quasiCoherentDerivedCategory X} (φ : E ⟶ F)
    (hφ : IsIso ((quasiCoherentDerivedPushforward f
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).map φ)) : IsIso φ := by
  have : IsIso ((derivedPushforward f).map φ.hom) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _).map ((quasiCoherentDerivedPushforward f
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).map φ)))
  exact isIso_of_isIso_derivedPushforward_map_of_isAffineHom f φ

/-- The map `Rf_*𝒪_X ⊗ᴸ K ⟶ Rf_*(Lf^*K)` of the projection formula is invertible. -/
private theorem isIso_unitProjection (f : X ⟶ Y) (K : quasiCoherentDerivedCategory Y) :
    IsIso (DCAG.CategoryTheory.BaseChange.unitProjection (qcqsAdjunction f)
      (quasiCoherentDerivedTensorSwap X) (quasiCoherentDerivedTensorSwap Y)
      (quasiCoherentDerivedPullbackTensorIso f).hom (𝟙_ (quasiCoherentDerivedCategory X))
      (DCAG.CategoryTheory.BaseChange.swapLeftUnitor
        (quasiCoherentDerivedTensorIsoCurriedTensor X)) K) := by
  have : IsIso (adjunctionTensorMap (qcqsAdjunction f) (quasiCoherentDerivedTensorSwap Y)
      (quasiCoherentDerivedTensorSwap X)
      (Functor.Monoidal.swapTensorIso (quasiCoherentDerivedPullback' f)
        (quasiCoherentDerivedTensorIsoCurriedTensor Y)
        (quasiCoherentDerivedTensorIsoCurriedTensor X)).hom
      (𝟙_ (quasiCoherentDerivedCategory X)) K) :=
    isIso_projectionFormulaMap_of_qcqs f _ K
  exact DCAG.CategoryTheory.BaseChange.isIso_unitProjection_of_isIso
    (quasiCoherentDerivedTensorIsoCurriedTensor Y) (quasiCoherentDerivedTensorIsoCurriedTensor X)
    (qcqsAdjunction f) (fun P Q ↦ (quasiCoherentDerivedPullback_δ_braiding f P Q).symm) K

/-- For `f`, `g` Tor independent, `Rg'_*` of the base change map at `K` is invertible if the
comparison map `Lf^*J ⊗ᴸ a(K) ⟶ a(J ⊗ᴸ K)` for `J = Rg_*𝒪_{Y'}` is. -/
private theorem isIso_quasiCoherentDerivedPushforward_map_rightAdjointBaseChange
    (sq : IsPullback g' f' f g) (hTor : TorIndependent f g) (K : quasiCoherentDerivedCategory Y)
    (hK : IsIso (compareWithPullbackTensor f
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (quasiCoherentDerivedPullbackTensorIso f).hom
        (twistedInverseImageAdjunction f (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
        ((quasiCoherentDerivedPushforward g
          (isQuasicoherent_homology_derivedPushforward_of_qcqs g)).obj
          (𝟙_ (quasiCoherentDerivedCategory Y'))) K))
    [IsIso (DCAG.CategoryTheory.BaseChange.rightAdjointSquare (qcqsAdjunction f)
      (qcqsAdjunction f') (qcqsAdjunction g) (qcqsAdjunction g')
      (quasiCoherentDerivedPullbackCompIso f' g)
      (quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr sq.w)
      (twistedInverseImageAdjunction f (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
      (twistedInverseImageAdjunction f'
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f')))] :
    IsIso ((quasiCoherentDerivedPushforward g'
      (isQuasicoherent_homology_derivedPushforward_of_qcqs g')).map
      ((DCAG.CategoryTheory.BaseChange.rightAdjointBaseChange (qcqsAdjunction f)
        (qcqsAdjunction f') (qcqsAdjunction g) (qcqsAdjunction g')
        (quasiCoherentDerivedPullbackCompIso f' g)
        (quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr sq.w)
        (twistedInverseImageAdjunction f (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
        (twistedInverseImageAdjunction f'
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))).app K)) := by
  let ef := quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr sq.w
  have : NatTrans.IsMonoidal ef.hom :=
    inferInstanceAs (NatTrans.IsMonoidal ((quasiCoherentDerivedPullbackCompIso g' f).hom ≫
      (quasiCoherentDerivedPullbackCongr sq.w).hom))
  have := isIso_twoSquare_of_torIndependent sq hTor
  have (E : quasiCoherentDerivedCategory X) (H : quasiCoherentDerivedCategory Y) :
      IsIso (adjunctionTensorMap (qcqsAdjunction f) (quasiCoherentDerivedTensorSwap Y)
        (quasiCoherentDerivedTensorSwap X) (quasiCoherentDerivedPullbackTensorIso f).hom E H) :=
    isIso_projectionFormulaMap_of_qcqs f E H
  have := isIso_quasiCoherentTransposedUnitBaseChange
    (isQuasicoherent_homology_derivedPushforward_of_qcqs g')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs g) sq hTor
    _ _ (Functor.OplaxMonoidal.η (quasiCoherentDerivedPullback' f'))
  have := isIso_unitProjection g K
  have := isIso_unitProjection g'
    ((twistedInverseImage f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj K)
  rw [← rightAdjointTensorComparison_eq_compareWithPullbackTensor] at hK
  exact DCAG.CategoryTheory.BaseChange.isIso_map_rightAdjointBaseChange _ _ _ _ _ ef _ _
    _ (quasiCoherentDerivedTensorSwap Y') _ (quasiCoherentDerivedTensorSwap X')
    (quasiCoherentDerivedPullbackTensorIso f).hom (quasiCoherentDerivedPullbackTensorIso f').hom
    (quasiCoherentDerivedPullbackTensorIso g).hom (quasiCoherentDerivedPullbackTensorIso g').hom
    _ _ _ _ (Functor.OplaxMonoidal.η (quasiCoherentDerivedPullback' f')) K
    (DCAG.CategoryTheory.BaseChange.tensorComparisonCompatible_swapTensorIso
      _ _ _ _ (quasiCoherentDerivedPullbackCompIso f' g) ef _ _)
    (DCAG.CategoryTheory.BaseChange.swapTensorIso_comp_map_swapLeftUnitor _ _
      (quasiCoherentDerivedPullback' f'))

/-- For a cartesian square of quasi-compact and quasi-separated schemes with `g` affine and `f`, `g`
Tor independent, the base change map `L(g')^*a(K) ⟶ a'(Lg^*K)` of [Stacks, Tag 0AA6] is invertible
at `K` if the comparison map `Lf^*J ⊗ᴸ a(K) ⟶ a(J ⊗ᴸ K)` of [Stacks, Tag 0A9S] is, for
`J = Rg_*𝒪_{Y'}`.  See also [Stacks, Tag 0AA8]. -/
theorem isIso_twistedInverseImageBaseChangeMap_app_of_isIso_compareWithPullbackTensor
    (sq : IsPullback g' f' f g) [IsAffineHom g] (hTor : TorIndependent f g)
    (K : quasiCoherentDerivedCategory Y)
    (hK : IsIso (compareWithPullbackTensor f
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (quasiCoherentDerivedPullbackTensorIso f).hom
        (twistedInverseImageAdjunction f (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
        ((quasiCoherentDerivedPushforward g
          (isQuasicoherent_homology_derivedPushforward_of_qcqs g)).obj
          (𝟙_ (quasiCoherentDerivedCategory Y'))) K)) :
    haveI := isIso_twistedInverseImagePushforwardBaseChange_of_torIndependent sq hTor
    IsIso ((twistedInverseImageBaseChangeMap g' f' f g
      (isQuasicoherent_homology_derivedPushforward_of_qcqs g')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs g)
      sq).app K) := by
  have := isIso_twistedInverseImagePushforwardBaseChange_of_torIndependent sq hTor
  have : IsAffineHom g' := MorphismProperty.of_isPullback sq.flip inferInstance
  have := isIso_twoSquare_of_torIndependent sq hTor
  have := DCAG.CategoryTheory.BaseChange.isIso_rightAdjointSquare (qcqsAdjunction f)
    (qcqsAdjunction f') (qcqsAdjunction g) (qcqsAdjunction g')
    (quasiCoherentDerivedPullbackCompIso f' g)
    (quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr sq.w)
    (twistedInverseImageAdjunction f (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
    (twistedInverseImageAdjunction f' (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))
  rw [twistedInverseImageBaseChangeMap_eq_rightAdjointBaseChange sq]
  exact isIso_of_isIso_quasiCoherentDerivedPushforward_map g' _
    (isIso_quasiCoherentDerivedPushforward_map_rightAdjointBaseChange sq hTor K hK)

end Reduction

end DCAG.Duality
