/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekComparisonIndependence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.ClosureCompactification
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.CompactificationMap
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekComparisonLocal

/-!
# The comparison map of the upper shriek functor and the compactification

The map `Lf^* K ⊗ f^! 𝒪_Y ⟶ f^! K` of [Stacks, Tag 0B6T] is defined with a compactification of `f`.
This file shows that it is an isomorphism for one compactification if and only if it is for another
that maps to it.  It also computes it for the closure of a closed subscheme of an open.

## Main results

* `DCAG.Duality.isIso_map_comparisonMap_congr`, `DCAG.Duality.isIso_map_comparisonMap_comp_iff`:
  comparison maps of equal and of composed morphisms.
* `DCAG.Duality.isIso_map_comparisonMap_iff_of_compactificationMap`: independence of the
  compactification.
* `DCAG.Duality.isIso_map_comparisonMap_of_closedInOpen`: the closure of a closed subscheme of an
  open.

## References

* [Stacks Project, Tag 0B6R](https://stacks.math.columbia.edu/tag/0B6R)
* [Stacks Project, Tag 0B6T](https://stacks.math.columbia.edu/tag/0B6T)
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace DCAG.Duality

/-- Equal morphisms have the same comparison maps. -/
theorem isIso_map_comparisonMap_congr {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y] {q q' : X ⟶ Y} (h : q = q')
    [∀ (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y),
      IsIso (projectionFormulaMap q (isQuasicoherent_homology_derivedPushforward_of_qcqs q)
        (quasiCoherentDerivedPullbackTensorIso q).hom E K)]
    [∀ (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y),
      IsIso (projectionFormulaMap q' (isQuasicoherent_homology_derivedPushforward_of_qcqs q')
        (quasiCoherentDerivedPullbackTensorIso q').hom E K)]
    {E : Type*} [Category E] (H : quasiCoherentDerivedCategory X ⥤ E)
    (K L : quasiCoherentDerivedCategory Y) :
    IsIso (H.map ((quasiCoherentDerivedAdjunction q (isQuasicoherent_homology_derivedPullback' q)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs q)).comparisonMap
        (twistedInverseImageAdjunction q (isQuasicoherent_homology_derivedPushforward_of_qcqs q))
          K L)) ↔
      IsIso (H.map ((quasiCoherentDerivedAdjunction q'
        (isQuasicoherent_homology_derivedPullback' q')
          (isQuasicoherent_homology_derivedPushforward_of_qcqs q')).comparisonMap
        (twistedInverseImageAdjunction q' (isQuasicoherent_homology_derivedPushforward_of_qcqs q'))
          K L)) := by
  subst h; rfl

section Comp

variable {Z X Y : Scheme.{u}} (g : Z ⟶ X) (q : X ⟶ Y) [CompactSpace Z] [QuasiSeparatedSpace Z]
  [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
  [∀ (E : quasiCoherentDerivedCategory Z) (K : quasiCoherentDerivedCategory X),
    IsIso (projectionFormulaMap g (isQuasicoherent_homology_derivedPushforward_of_qcqs g)
      (quasiCoherentDerivedPullbackTensorIso g).hom E K)]
  [∀ (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y),
    IsIso (projectionFormulaMap q (isQuasicoherent_homology_derivedPushforward_of_qcqs q)
      (quasiCoherentDerivedPullbackTensorIso q).hom E K)]
  [∀ (E : quasiCoherentDerivedCategory Z) (K : quasiCoherentDerivedCategory Y),
    IsIso (projectionFormulaMap (g ≫ q)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (g ≫ q))
      (quasiCoherentDerivedPullbackTensorIso (g ≫ q)).hom E K)]

/-- A functor maps the comparison map of `g ≫ q` to an isomorphism if and only if it does so for
the comparison map of the composite of the adjunctions ([Stacks, Tag 0B6R]). -/
theorem isIso_map_comparisonMap_comp_iff {E : Type*} [Category E]
    (H : quasiCoherentDerivedCategory Z ⥤ E) (K L : quasiCoherentDerivedCategory Y) :
    IsIso (H.map ((quasiCoherentDerivedAdjunction (g ≫ q)
        (isQuasicoherent_homology_derivedPullback' (g ≫ q))
        (isQuasicoherent_homology_derivedPushforward_of_qcqs (g ≫ q))).comparisonMap
        (twistedInverseImageAdjunction (g ≫ q)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs (g ≫ q))) K L)) ↔
      IsIso (H.map (((quasiCoherentDerivedAdjunction q (isQuasicoherent_homology_derivedPullback' q)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs q)).comp
        (quasiCoherentDerivedAdjunction g (isQuasicoherent_homology_derivedPullback' g)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs g))).comparisonMap
        ((twistedInverseImageAdjunction g
          (isQuasicoherent_homology_derivedPushforward_of_qcqs g)).comp
          (twistedInverseImageAdjunction q
            (isQuasicoherent_homology_derivedPushforward_of_qcqs q))) K L)) := by
  rw [Adjunction.isIso_map_comparisonMap_iff_of_iso
    ((quasiCoherentDerivedAdjunction q (isQuasicoherent_homology_derivedPullback' q)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs q)).comp
      (quasiCoherentDerivedAdjunction g (isQuasicoherent_homology_derivedPullback' g)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs g)))
    (quasiCoherentDerivedAdjunction (g ≫ q) (isQuasicoherent_homology_derivedPullback' (g ≫ q))
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (g ≫ q)))
    (quasiCoherentDerivedPullbackCompIso g q)
    (NatTrans.IsMonoidal.δ_comp_tensorHom (quasiCoherentDerivedPullbackCompIso g q).hom),
    H.map_comp, isIso_comp_right_iff]

end Comp

/-- Let `f'` be the base change of a proper morphism `f` along an open immersion `j`.  The
restriction of the comparison map of `f ≫ p` along the base change of `j` is an isomorphism if and
only if `f'^×` maps the restriction along `j` of that of `p` to one, for `L` and `K ⊗ L` bounded
below. -/
private theorem isIso_map_pullback_comparisonMap_comp_iff {U V X Y B : Scheme.{u}}
    [CompactSpace U] [QuasiSeparatedSpace U] [CompactSpace V] [QuasiSeparatedSpace V]
    [CompactSpace X] [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y] [CompactSpace B]
    [QuasiSeparatedSpace B] {j' : U ⟶ X} {f' : U ⟶ V} {f : X ⟶ Y} {j : V ⟶ Y}
    (p : Y ⟶ B) (sq : IsPullback j' f' f j) [IsOpenImmersion j] [IsNoetherian Y]
    [IsProper f]
    [∀ (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y),
      IsIso (projectionFormulaMap f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (quasiCoherentDerivedPullbackTensorIso f).hom E K)]
    [∀ (E : quasiCoherentDerivedCategory Y) (K : quasiCoherentDerivedCategory B),
      IsIso (projectionFormulaMap p (isQuasicoherent_homology_derivedPushforward_of_qcqs p)
        (quasiCoherentDerivedPullbackTensorIso p).hom E K)]
    [∀ (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory B),
      IsIso (projectionFormulaMap (f ≫ p)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs (f ≫ p))
        (quasiCoherentDerivedPullbackTensorIso (f ≫ p)).hom E K)]
    [∀ (E : quasiCoherentDerivedCategory U) (K : quasiCoherentDerivedCategory V),
      IsIso (projectionFormulaMap f' (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
        (quasiCoherentDerivedPullbackTensorIso f').hom E K)]
    [∀ A C : quasiCoherentDerivedCategory V,
      IsIso ((quasiCoherentDerivedAdjunction f' (isQuasicoherent_homology_derivedPullback' f')
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f')).comparisonMap
        (twistedInverseImageAdjunction f'
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f')) A C)]
    (K L : quasiCoherentDerivedCategory B) (hL : DerivedCategoryB.IsBoundedBelow L.obj)
    (hKL : DerivedCategoryB.IsBoundedBelow (K ⊗ L).obj) :
    IsIso ((quasiCoherentDerivedPullback' j').map
        ((quasiCoherentDerivedAdjunction (f ≫ p)
          (isQuasicoherent_homology_derivedPullback' (f ≫ p))
          (isQuasicoherent_homology_derivedPushforward_of_qcqs (f ≫ p))).comparisonMap
          (twistedInverseImageAdjunction (f ≫ p)
            (isQuasicoherent_homology_derivedPushforward_of_qcqs (f ≫ p))) K L)) ↔
      IsIso ((twistedInverseImage f' (isQuasicoherent_homology_derivedPushforward_of_qcqs f')).map
        ((quasiCoherentDerivedPullback' j).map
          ((quasiCoherentDerivedAdjunction p (isQuasicoherent_homology_derivedPullback' p)
            (isQuasicoherent_homology_derivedPushforward_of_qcqs p)).comparisonMap
            (twistedInverseImageAdjunction p
              (isQuasicoherent_homology_derivedPushforward_of_qcqs p)) K L))) := by
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
  have := isNoetherian_of_isProper f
  have : IsProper f' := MorphismProperty.of_isPullback sq inferInstance
  have := isNoetherian_of_isOpenImmersion j
  have := isNoetherian_of_isProper f'
  rw [isIso_map_comparisonMap_comp_iff f p]
  have := isIso_twoSquare_of_isOpenImmersion j' f' f j sq
  have := isIso_δ_quasiCoherentDerivedPullback j
  have := isIso_δ_quasiCoherentDerivedPullback j'
  have := isIso_rightAdjointBaseChange_app_of_isOpenImmersion j' f' f j sq _
    (isBoundedBelow_twistedInverseImage_obj p L hL)
  have := isIso_rightAdjointBaseChange_app_of_isOpenImmersion j' f' f j sq _
    (isBoundedBelow_twistedInverseImage_obj p (K ⊗ L) hKL)
  exact DCAG.CategoryTheory.BaseChange.isIso_map_comparisonMap_comp_iff
    (quasiCoherentDerivedAdjunction p (isQuasicoherent_homology_derivedPullback' p)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs p))
    (twistedInverseImageAdjunction p (isQuasicoherent_homology_derivedPushforward_of_qcqs p))
    (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
    (quasiCoherentDerivedAdjunction f' (isQuasicoherent_homology_derivedPullback' f')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))
    (quasiCoherentDerivedAdjunction j (isQuasicoherent_homology_derivedPullback' j)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j))
    (quasiCoherentDerivedAdjunction j' (isQuasicoherent_homology_derivedPullback' j')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j'))
    _ _ (squareComposite_δ_compat_quasiCoherentDerivedPullback j' f' f j sq.w)
    (twistedInverseImageAdjunction f (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
    (twistedInverseImageAdjunction f'
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f')) K L

section CompactificationData

variable {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] [IsNoetherian S]
  {X Y : FTS S} (f : X ⟶ Y) (c₁ c₂ : CompactificationOf (Over.mk f.left))
  (g : c₁.space ⟶ c₂.space) [IsProper g]
  [∀ (E : quasiCoherentDerivedCategory c₁.space) (K : quasiCoherentDerivedCategory Y.left),
    IsIso (projectionFormulaMap c₁.toBase
      (isQuasicoherent_homology_derivedPushforward_of_qcqs c₁.toBase)
      (quasiCoherentDerivedPullbackTensorIso c₁.toBase).hom E K)]
  [∀ (E : quasiCoherentDerivedCategory c₂.space) (K : quasiCoherentDerivedCategory Y.left),
    IsIso (projectionFormulaMap c₂.toBase
      (isQuasicoherent_homology_derivedPushforward_of_qcqs c₂.toBase)
      (quasiCoherentDerivedPullbackTensorIso c₂.toBase).hom E K)]
  [∀ (E : quasiCoherentDerivedCategory c₁.space) (K : quasiCoherentDerivedCategory c₂.space),
    IsIso (projectionFormulaMap g (isQuasicoherent_homology_derivedPushforward_of_qcqs g)
      (quasiCoherentDerivedPullbackTensorIso g).hom E K)]
  [∀ (E : quasiCoherentDerivedCategory c₁.space) (K : quasiCoherentDerivedCategory Y.left),
    IsIso (projectionFormulaMap (g ≫ c₂.toBase)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (g ≫ c₂.toBase))
      (quasiCoherentDerivedPullbackTensorIso (g ≫ c₂.toBase)).hom E K)]
  [∀ (E : quasiCoherentDerivedCategory X.left) (K : quasiCoherentDerivedCategory X.left),
    IsIso (projectionFormulaMap (𝟙 X.left)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 X.left))
      (quasiCoherentDerivedPullbackTensorIso (𝟙 X.left)).hom E K)]

/-- Let `g : X̄₁ ⟶ X̄₂` be a proper morphism of compactifications of `X` over `Y` with `g⁻¹(X) =
X`.  The restriction to `X` of the comparison map of the first at `(K, L)` is an isomorphism if and
only if that of the second is, for `L` and `K ⊗ L` bounded below ([Stacks, Tag 0B6T]). -/
theorem isIso_map_comparisonMap_iff_of_compactificationMap (hg : g ≫ c₂.toBase = c₁.toBase)
    (sq : IsPullback c₁.immersion (𝟙 X.left) g c₂.immersion)
    (K L : quasiCoherentDerivedCategory Y.left) (hL : DerivedCategoryB.IsBoundedBelow L.obj)
    (hKL : DerivedCategoryB.IsBoundedBelow (K ⊗ L).obj) :
    IsIso ((quasiCoherentDerivedPullback' c₁.immersion).map
        ((quasiCoherentDerivedAdjunction c₁.toBase
          (isQuasicoherent_homology_derivedPullback' c₁.toBase)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs c₁.toBase)).comparisonMap
          (twistedInverseImageAdjunction c₁.toBase
            (isQuasicoherent_homology_derivedPushforward_of_qcqs c₁.toBase)) K L)) ↔
      IsIso ((quasiCoherentDerivedPullback' c₂.immersion).map
        ((quasiCoherentDerivedAdjunction c₂.toBase
          (isQuasicoherent_homology_derivedPullback' c₂.toBase)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs c₂.toBase)).comparisonMap
          (twistedInverseImageAdjunction c₂.toBase
            (isQuasicoherent_homology_derivedPushforward_of_qcqs c₂.toBase)) K L)) := by
  have : (quasiCoherentDerivedPushforward (𝟙 X.left)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 X.left))).IsEquivalence :=
    Functor.isEquivalence_of_iso (quasiCoherentDerivedPushforwardIdIso X.left _).symm
  have : ∀ A B : quasiCoherentDerivedCategory X.left,
      IsIso ((quasiCoherentDerivedAdjunction (𝟙 X.left)
        (isQuasicoherent_homology_derivedPullback' (𝟙 X.left))
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 X.left))).comparisonMap
        (twistedInverseImageAdjunction (𝟙 X.left)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 X.left))) A B) :=
    fun A B ↦ Adjunction.isIso_comparisonMap_of_isEquivalence _ _ A B
  rw [isIso_map_comparisonMap_congr hg.symm,
    isIso_map_pullback_comparisonMap_comp_iff c₂.toBase sq K L hL hKL]
  exact NatIso.isIso_map_iff (twistedInverseImageIdIso X.left _) _

end CompactificationData

section ClosedInOpen

open CompactificationOf

variable {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] {U V : FTS S} (g : U ⟶ V)
  {A P : Scheme.{u}} [IsNoetherian P] [CompactSpace A] [QuasiSeparatedSpace A]
  (π : P ⟶ V.left) [IsProper π] (a : A ⟶ P) [IsOpenImmersion a] (ι : U.left ⟶ A)
  [IsClosedImmersion ι]
  [∀ (E : quasiCoherentDerivedCategory P) (K : quasiCoherentDerivedCategory V.left),
    IsIso (projectionFormulaMap π (isQuasicoherent_homology_derivedPushforward_of_qcqs π)
      (quasiCoherentDerivedPullbackTensorIso π).hom E K)]
  [∀ (E : quasiCoherentDerivedCategory (closedInOpenImmersion a ι).image)
    (K : quasiCoherentDerivedCategory P),
    IsIso (projectionFormulaMap (closedInOpenImmersion a ι).imageι
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (closedInOpenImmersion a ι).imageι)
      (quasiCoherentDerivedPullbackTensorIso (closedInOpenImmersion a ι).imageι).hom E K)]
  [∀ (E : quasiCoherentDerivedCategory U.left) (K : quasiCoherentDerivedCategory A),
    IsIso (projectionFormulaMap ι (isQuasicoherent_homology_derivedPushforward_of_qcqs ι)
      (quasiCoherentDerivedPullbackTensorIso ι).hom E K)]
  [∀ (E : quasiCoherentDerivedCategory (closedInOpenImmersion a ι).image)
    (K : quasiCoherentDerivedCategory V.left),
    IsIso (projectionFormulaMap ((closedInOpenImmersion a ι).imageι ≫ π)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs ((closedInOpenImmersion a ι).imageι ≫ π))
      (quasiCoherentDerivedPullbackTensorIso ((closedInOpenImmersion a ι).imageι ≫ π)).hom E K)]

/-- Let `g : U ⟶ V` be the composite of a closed immersion `ι : U ⟶ A`, an open immersion `A ⟶ P`
and a proper morphism `π : P ⟶ V` with `P` Noetherian, and let `Z` be the closure of `U` in `P`.
Let `L` and `K ⊗ L` be bounded below.  If the comparison map of `π` at `(K, L)` and all comparison
maps of `ι` are isomorphisms, then the comparison map of `Z ⟶ V` at `(K, L)` is an isomorphism on
`U`. -/
theorem isIso_map_comparisonMap_of_closedInOpen
    (K L : quasiCoherentDerivedCategory V.left) (hL : DerivedCategoryB.IsBoundedBelow L.obj)
    (hKL : DerivedCategoryB.IsBoundedBelow (K ⊗ L).obj)
    (hπ : IsIso ((quasiCoherentDerivedAdjunction π (isQuasicoherent_homology_derivedPullback' π)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs π)).comparisonMap
      (twistedInverseImageAdjunction π
        (isQuasicoherent_homology_derivedPushforward_of_qcqs π)) K L))
    (hι : ∀ B C : quasiCoherentDerivedCategory A,
      IsIso ((quasiCoherentDerivedAdjunction ι (isQuasicoherent_homology_derivedPullback' ι)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs ι)).comparisonMap
      (twistedInverseImageAdjunction ι
        (isQuasicoherent_homology_derivedPushforward_of_qcqs ι)) B C)) :
    IsIso ((quasiCoherentDerivedPullback' (closedInOpenImmersion a ι).toImage).map
      ((quasiCoherentDerivedAdjunction ((closedInOpenImmersion a ι).imageι ≫ π)
        (isQuasicoherent_homology_derivedPullback' ((closedInOpenImmersion a ι).imageι ≫ π))
      (isQuasicoherent_homology_derivedPushforward_of_qcqs
        ((closedInOpenImmersion a ι).imageι ≫ π))).comparisonMap
        (twistedInverseImageAdjunction ((closedInOpenImmersion a ι).imageι ≫ π)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs
            ((closedInOpenImmersion a ι).imageι ≫ π))) K L)) := by
  exact (isIso_map_pullback_comparisonMap_comp_iff π (isPullback_closedInOpen a ι) K L hL hKL).2
    inferInstance

end ClosedInOpen

end DCAG.Duality

end
