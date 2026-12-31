/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekComparisonLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.OpenBaseChangeComparison
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.CompositionMonoidal
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekPullbackComparisonCanonicalMaps
public import Preliminaries.Categories.Monoidal.ComparisonMapBaseChange

/-!
# The comparison map of the upper shriek functor on opens

For a morphism `f` with compactification `f = f̄ ∘ j`, the map `Lf^* K ⊗ f^! 𝒪_Y ⟶ f^! K`
([Stacks, Tag 0B6T]) is up to isomorphisms the restriction along `j` of the comparison map
`Lf̄^* K ⊗ f̄^× 𝒪_Y ⟶ f̄^×(K ⊗ 𝒪_Y)` of the monoidal adjunction `Lf̄^* ⊣ Rf̄_*`.  This file compares
the comparison maps of a proper morphism and of its base change to an open.

## Main results

* `DCAG.Duality.isIso_map_comparisonMap_baseChange_iff`: on an open of the target, the comparison
  map is that of the base change, for bounded below complexes ([Stacks, Tag 0B6P],
  [Stacks, Tag 0A9P]).
* `DCAG.Duality.isIso_upperShriekCompareWithPullback_iff`: the map `Lf^* K ⊗ f^! 𝒪_Y ⟶ f^! K` is an
  isomorphism if and only if the restriction of the comparison map is.

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 0A9P](https://stacks.math.columbia.edu/tag/0A9P)
* [Stacks Project, Tag 0B6P](https://stacks.math.columbia.edu/tag/0B6P)
* [Stacks Project, Tag 0B6T](https://stacks.math.columbia.edu/tag/0B6T)
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.Duality.DerivedPushforward

universe u

namespace DCAG.Duality

section Projection

variable {X Y : Scheme.{u}} (q : X ⟶ Y)
  (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward q).obj K.obj)).IsQuasicoherent)
  [∀ (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y),
    IsIso (projectionFormulaMap q hpush
      (quasiCoherentDerivedPullbackTensorIso q).hom E K)]

/-- The projection maps of the adjunction `Lq^* ⊣ Rq_*` on `D_QCoh` are isomorphisms if the maps of
the projection formula are ([Stacks, Tag 08EU]). -/
instance isIso_projectionMap_quasiCoherentDerivedAdjunction (K : quasiCoherentDerivedCategory Y)
    (E : quasiCoherentDerivedCategory X) :
    IsIso ((quasiCoherentDerivedAdjunction q (isQuasicoherent_homology_derivedPullback' q)
      hpush).projectionMap K E) :=
  isIso_projectionMap_of_isIso_projectionFormulaMap q hpush _
    (quasiCoherentDerivedPullbackTensorIso_hom_app q) K E

end Projection

/-- A composite of five morphisms, the outer four of them isomorphisms, is an isomorphism if and
only if the middle one is. -/
private lemma isIso_comp₅_iff {C : Type*} [Category C] {A B C' D E F : C} (a : A ⟶ B)
    (b : B ⟶ C') (c : C' ⟶ D) (d : D ⟶ E) (e : E ⟶ F) [IsIso a] [IsIso b] [IsIso d] [IsIso e] :
    IsIso (a ≫ (b ≫ c ≫ d) ≫ e) ↔ IsIso c := by
  rw [isIso_comp_left_iff, isIso_comp_right_iff, isIso_comp_left_iff, isIso_comp_right_iff]

/-- The derived pullback commutes with tensor products on `D_QCoh`. -/
theorem isIso_δ_quasiCoherentDerivedPullback {P Q : Scheme.{u}} (g : P ⟶ Q)
    (A B : quasiCoherentDerivedCategory Q) :
    IsIso (Functor.OplaxMonoidal.δ (quasiCoherentDerivedPullback' g) A B) :=
  ⟨⟨Functor.LaxMonoidal.μ _ _ _, Functor.Monoidal.δ_μ _ _ _, Functor.Monoidal.μ_δ _ _ _⟩⟩

/-- For a commutative square of schemes, the two composites of derived pullbacks are isomorphic
compatibly with tensor products. -/
theorem squareComposite_δ_compat_quasiCoherentDerivedPullback {U X V Y : Scheme.{u}} (j' : U ⟶ X)
    (f' : U ⟶ V) (f : X ⟶ Y) (j : V ⟶ Y) (w : j' ≫ f = f' ≫ j)
    (K N : quasiCoherentDerivedCategory Y) :
    let σ := DCAG.AffineProjectionFormula.squareCompositeIso
      (quasiCoherentDerivedPullbackCompIso f' j)
      (quasiCoherentDerivedPullbackCompIso j' f ≪≫ quasiCoherentDerivedPullbackCongr w)
    (quasiCoherentDerivedPullback' f').map
          (Functor.OplaxMonoidal.δ (quasiCoherentDerivedPullback' j) K N) ≫
        Functor.OplaxMonoidal.δ (quasiCoherentDerivedPullback' f')
          ((quasiCoherentDerivedPullback' j).obj K) ((quasiCoherentDerivedPullback' j).obj N) ≫
        (σ.hom.app K ⊗ₘ σ.hom.app N) =
      σ.hom.app (K ⊗ N) ≫ (quasiCoherentDerivedPullback' j').map
          (Functor.OplaxMonoidal.δ (quasiCoherentDerivedPullback' f) K N) ≫
        Functor.OplaxMonoidal.δ (quasiCoherentDerivedPullback' j')
          ((quasiCoherentDerivedPullback' f).obj K) ((quasiCoherentDerivedPullback' f).obj N) :=
  have : NatTrans.IsMonoidal
      (quasiCoherentDerivedPullbackCompIso j' f ≪≫ quasiCoherentDerivedPullbackCongr w).hom :=
    inferInstanceAs (NatTrans.IsMonoidal ((quasiCoherentDerivedPullbackCompIso j' f).hom ≫
      (quasiCoherentDerivedPullbackCongr w).hom))
  DCAG.CategoryTheory.BaseChange.squareComposite_δ_compat _ _
    (NatTrans.IsMonoidal.δ_comp_tensorHom (quasiCoherentDerivedPullbackCompIso f' j).hom)
    (NatTrans.IsMonoidal.δ_comp_tensorHom
      (quasiCoherentDerivedPullbackCompIso j' f ≪≫ quasiCoherentDerivedPullbackCongr w).hom) K N

section BaseChange

variable {U X V Y : Scheme.{u}} (j' : U ⟶ X) (f' : U ⟶ V) (f : X ⟶ Y) (j : V ⟶ Y)
  [IsOpenImmersion j] [IsNoetherian Y] [IsProper f]

/-- Let `f : X ⟶ Y` be proper with `Y` Noetherian, and let `f'` be its base change along an open
immersion `j : V ⟶ Y`.  A functor maps the restriction of the comparison map of `f` at `(K, L)` to
an isomorphism if and only if it does so for the comparison map of `f'` at `(Lj^* K, Lj^* L)`, if
`L` and `K ⊗ L` are bounded below ([Stacks, Tags 0B6P, 0A9P]). -/
theorem isIso_map_comparisonMap_baseChange_iff (sq : IsPullback j' f' f j)
    [∀ (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y),
      IsIso (projectionFormulaMap f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (quasiCoherentDerivedPullbackTensorIso f).hom E K)]
    [∀ (E : quasiCoherentDerivedCategory U) (K : quasiCoherentDerivedCategory V),
      haveI := isNoetherian_of_isOpenImmersion j
      haveI : IsProper f' := MorphismProperty.of_isPullback sq inferInstance
      IsIso (projectionFormulaMap f' (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
        (quasiCoherentDerivedPullbackTensorIso f').hom E K)]
    {E : Type*} [Category E] (H : quasiCoherentDerivedCategory U ⥤ E)
    (K L : quasiCoherentDerivedCategory Y) (hL : DerivedCategoryB.IsBoundedBelow L.obj)
    (hKL : DerivedCategoryB.IsBoundedBelow (K ⊗ L).obj) :
    haveI := isNoetherian_of_isProper f
    haveI := isNoetherian_of_isOpenImmersion j
    haveI : IsProper f' := MorphismProperty.of_isPullback sq inferInstance
    haveI := isNoetherian_of_isProper f'
    IsIso (H.map ((quasiCoherentDerivedPullback' j').map
        ((quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).comparisonMap
          (twistedInverseImageAdjunction f
            (isQuasicoherent_homology_derivedPushforward_of_qcqs f)) K L))) ↔
      IsIso (H.map ((quasiCoherentDerivedAdjunction f'
          (isQuasicoherent_homology_derivedPullback' f')
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f')).comparisonMap
          (twistedInverseImageAdjunction f'
            (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))
          ((quasiCoherentDerivedPullback' j).obj K)
          ((quasiCoherentDerivedPullback' j).obj L))) := by
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
  have := isNoetherian_of_isProper f
  have : IsProper f' := MorphismProperty.of_isPullback sq inferInstance
  have := isNoetherian_of_isOpenImmersion j
  have := isNoetherian_of_isProper f'
  have := isIso_twoSquare_of_isOpenImmersion j' f' f j sq
  have := isIso_rightAdjointBaseChange_app_of_isOpenImmersion j' f' f j sq L hL
  have := isIso_rightAdjointBaseChange_app_of_isOpenImmersion j' f' f j sq (K ⊗ L) hKL
  have := isIso_δ_quasiCoherentDerivedPullback j
  have := isIso_δ_quasiCoherentDerivedPullback j'
  exact DCAG.CategoryTheory.BaseChange.isIso_map_comparisonMap_iff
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
    (squareComposite_δ_compat_quasiCoherentDerivedPullback j' f' f j sq.w)
    (twistedInverseImageAdjunction f (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
    (twistedInverseImageAdjunction f' (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))
    H K L

end BaseChange

section Mu

variable {S : Scheme.{u}} {X Y : AlgebraicGeometry.FTS S} (f : X ⟶ Y)
  (j : AlgebraicGeometry.CompactificationOf (Over.mk f.left)) [CompactSpace S]
  [QuasiSeparatedSpace S]

/-- The map `Lf^* K ⊗ f^! 𝒪_Y ⟶ f^! K` is an isomorphism if and only if the restriction to `X` of
the comparison map of the compactification at `(K, 𝒪_Y)` is. -/
theorem isIso_upperShriekCompareWithPullback_iff (K : quasiCoherentDerivedCategory Y.left) :
    IsIso (upperShriekCompareWithPullbackCanonical f j K) ↔
      IsIso ((quasiCoherentDerivedPullback' j.immersion).map
        ((quasiCoherentDerivedAdjunction j.toBase (isQuasicoherent_homology_derivedPullback' _)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase)).comparisonMap
          (twistedInverseImageAdjunction j.toBase
            (isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase))
          K (derivedStructureSheaf Y.left))) := by
  have e := compareWithPullbackTensor_eq_comparisonMap j.toBase
    (isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase)
    (quasiCoherentDerivedPullbackTensorIso j.toBase).hom
    (quasiCoherentDerivedPullbackTensorIso_hom_app j.toBase)
    (twistedInverseImageAdjunction j.toBase
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase))
    K (derivedStructureSheaf Y.left)
  have : IsIso (((quasiCoherentDerivedTensorIsoCurriedTensor Y.left).inv.app K).app
      (derivedStructureSheaf Y.left)) :=
    (((quasiCoherentDerivedTensorIsoCurriedTensor Y.left).app K).symm.app _).isIso_hom
  have : IsIso (((quasiCoherentDerivedTensorIsoCurriedTensor j.space).hom.app
      ((quasiCoherentDerivedPullback' j.toBase).obj K)).app
        ((twistedInverseImage j.toBase
          (isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase)).obj
            (derivedStructureSheaf Y.left))) :=
    (((quasiCoherentDerivedTensorIsoCurriedTensor j.space).app _).app _).isIso_hom
  have : IsIso ((quasiCoherentDerivedTensorRightUnitor Y.left).hom.app K) :=
    ((quasiCoherentDerivedTensorRightUnitor Y.left).app K).isIso_hom
  simp only [upperShriekCompareWithPullbackCanonical, twistedInverseImageCompareWithPullback,
    compareWithPullback, e, Functor.map_comp, isIso_comp_left_iff]
  refine @isIso_comp₅_iff _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · exact ((quasiCoherentDerivedPullbackTensorIso j.immersion).app _).isIso_inv
  · infer_instance
  · infer_instance
  · exact ((quasiCoherentDerivedPullback' j.immersion).mapIso
      ((twistedInverseImage j.toBase
        (isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase)).mapIso
          ((quasiCoherentDerivedTensorRightUnitor Y.left).app K))).isIso_hom

end Mu

end DCAG.Duality

end
