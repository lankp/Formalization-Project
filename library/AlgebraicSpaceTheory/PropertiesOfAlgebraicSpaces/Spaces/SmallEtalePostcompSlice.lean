/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtalePostcompSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcomp

/-!
# The localization at a chart along an étale morphism

## Main definitions

* `AlgebraicGeometry.Space.SmallEtale.postcompOverObj`: a chart of `X` over a chart `V` of `Y`, as a
  chart of `Y` over `V`.
* `AlgebraicGeometry.Space.SmallEtale.postcompOverInverse`: the functor from the charts of `X` over
  `V` to the charts of `Y` over `V`.
* `AlgebraicGeometry.Space.SmallEtale.postcompOverUnitIso`: the unit of `postcompOverEquivalence`.
* `AlgebraicGeometry.Space.SmallEtale.postcompOverCounitIso`: the counit of
  `postcompOverEquivalence`.
* `AlgebraicGeometry.Space.SmallEtale.postcompOverEquivalence`: for an étale morphism `f : Y ⟶ X`,
  the charts of `Y` over a chart `V` are the charts of `X` over `V`.

## Main results

* `CategoryTheory.Presieve.map_functor_comp`: the image of a presieve under `F ⋙ G` is the image
  under `G` of that under `F`.
* `AlgebraicGeometry.Space.SmallEtale.map_comp_comp_eq_of_comp_eq`: if `m ≫ l = l₀`, then `F.map m ≫
  F.map l ≫ c = F.map l₀ ≫ c`.
* `AlgebraicGeometry.Space.SmallEtale.map_id_comp_eq`: the image of an identity is an identity for
  composition.
* `AlgebraicGeometry.Space.SmallEtale.isEquivalence_overPostcomp`: Composition with `f` is an
  equivalence from the charts of `Y` over `V` to those of `X` over `V`.
* `AlgebraicGeometry.Space.SmallEtale.isEquivalence_postcompOverInverse`: the functor
  `postcompOverInverse` is an equivalence.
* `AlgebraicGeometry.Space.SmallEtale.coverPreserving_smallEtalePostcomp`: Composition with an étale
  morphism preserves coverings of charts.
* `AlgebraicGeometry.Space.SmallEtale.coverPreserving_overPostcomp`: Composition with `f` preserves
  coverings of charts over `V`.
* `AlgebraicGeometry.Space.SmallEtale.coverPreserving_postcompOverInverse`: the functor
  `postcompOverInverse` preserves coverings.
* `AlgebraicGeometry.Space.SmallEtale.isContinuous_overPostcomp`: Composition with `f` is continuous
  on the charts over `V`.
* `AlgebraicGeometry.Space.SmallEtale.isContinuous_postcompOverInverse`: the functor
  `postcompOverInverse` is continuous.
* `AlgebraicGeometry.Space.SmallEtale.isCocontinuous_overPostcomp`: Composition with `f` is
  cocontinuous on the charts over `V`.
* `AlgebraicGeometry.Space.SmallEtale.smallEtalePostcomp_cover_lift`: the charts of `Y` over `V`
  whose composition with `f` lies in a covering sieve of `V` in `X` form a covering sieve.

## References

* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.Presieve

/-- The image of a presieve under `F ⋙ G` is the image under `G` of that under `F`. -/
theorem map_functor_comp {C₀ : Type*} [Category C₀] {D₀ : Type*} [Category D₀]
    {E₀ : Type*} [Category E₀] (F : C₀ ⥤ D₀) (G : D₀ ⥤ E₀) {A : C₀} (R : Presieve A) :
    R.map (F ⋙ G) = (R.map F).map G := by
  refine le_antisymm (fun Z g hg ↦ ?_) (fun Z g hg ↦ ?_)
  · obtain ⟨hu⟩ := hg
    exact map_map (map_map hu)
  · obtain ⟨hu⟩ := hg
    obtain ⟨hv⟩ := hu
    exact map_map hv

end CategoryTheory.Presieve

namespace AlgebraicGeometry.Space.SmallEtale

/-- If `m ≫ l = l₀`, then `F.map m ≫ F.map l ≫ c = F.map l₀ ≫ c`. -/
theorem map_comp_comp_eq_of_comp_eq {C₀ : Type*} [Category C₀] {D₀ : Type*}
    [Category D₀] (F : C₀ ⥤ D₀) {A A' A'' : C₀} {T : D₀} (m : A ⟶ A') (l : A' ⟶ A'')
    {l₀ : A ⟶ A''} (c : F.obj A'' ⟶ T) (h : m ≫ l = l₀) :
    F.map m ≫ F.map l ≫ c = F.map l₀ ≫ c := by
  subst h
  rw [F.map_comp, Category.assoc]

/-- The image of an identity is an identity for composition. -/
theorem map_id_comp_eq {C₀ : Type*} [Category C₀] {D₀ : Type*} [Category D₀]
    (F : C₀ ⥤ D₀) {A : C₀} {T : D₀} (c : F.obj A ⟶ T) : F.map (𝟙 A) ≫ c = c := by
  rw [F.map_id, Category.id_comp]

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- A chart of `X` over a chart `V` of `Y`, as a chart of `Y` over `V`. -/
noncomputable def postcompOverObj (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (V : SmallEtale B S hS Y.1) (Z : Over ((smallEtalePostcomp B S hS f hf).obj V)) :
    Over V :=
  Over.mk (Y := ⟨CostructuredArrow.mk (yoneda.map Z.hom.hom.left ≫ V.obj.hom),
      etale_comp_of_scheme B S hS Z.hom.hom.left V.obj.hom
        (MorphismProperty.of_relative_map
          (P := MorphismProperty.inverseImage
            (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
            (BigFppfOver.toScheme B S hS)) (F := yoneda)
          (presheaf_etale_yoneda_map B S hS Z.hom.hom.left Z.left.property
            ((smallEtalePostcomp B S hS f hf).obj V).property (CostructuredArrow.w Z.hom.hom)))
        V.property⟩)
    (ObjectProperty.homMk (CostructuredArrow.homMk Z.hom.hom.left rfl))

/-- The functor from the charts of `X` over `V` to the charts of `Y` over `V`. -/
noncomputable def postcompOverInverse (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (V : SmallEtale B S hS Y.1) :
    Over ((smallEtalePostcomp B S hS f hf).obj V) ⥤ Over V where
  obj Z := postcompOverObj B S hS f hf V Z
  map {Z Z'} g :=
    have hw : g.left.hom.left ≫ Z'.hom.hom.left = Z.hom.hom.left :=
      congrArg (fun m ↦ m.hom.left) (Over.w g)
    Over.homMk (ObjectProperty.homMk (CostructuredArrow.homMk g.left.hom.left
        (map_comp_comp_eq_of_comp_eq yoneda g.left.hom.left Z'.hom.hom.left V.obj.hom hw)))
      (ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ hw))
  map_id Z := by ext; rfl
  map_comp g g' := by ext; rfl

/-- The unit of `postcompOverEquivalence`. -/
noncomputable def postcompOverUnitIso (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (V : SmallEtale B S hS Y.1) :
    𝟭 (Over V) ≅ Over.post (X := V) (smallEtalePostcomp B S hS f hf) ⋙
      postcompOverInverse B S hS f hf V :=
  NatIso.ofComponents
    (fun W ↦ Over.isoMk (ObjectProperty.isoMk (P := IsEtaleChart B S hS Y.1)
        (CostructuredArrow.isoMk (Iso.refl _)
          ((map_id_comp_eq yoneda (yoneda.map W.hom.hom.left ≫ V.obj.hom)).trans
            (CostructuredArrow.w W.hom.hom))))
      (ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (Category.id_comp _))))
    (fun _ ↦ Over.OverMorphism.ext (ObjectProperty.hom_ext _
      (CostructuredArrow.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))))

/-- The counit of `postcompOverEquivalence`. -/
noncomputable def postcompOverCounitIso (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (V : SmallEtale B S hS Y.1) :
    postcompOverInverse B S hS f hf V ⋙
        Over.post (X := V) (smallEtalePostcomp B S hS f hf) ≅
      𝟭 (Over ((smallEtalePostcomp B S hS f hf).obj V)) :=
  NatIso.ofComponents
    (fun Z ↦ Over.isoMk (ObjectProperty.isoMk (P := IsEtaleChart B S hS X.1)
        (CostructuredArrow.isoMk (Iso.refl _)
          ((map_id_comp_eq yoneda Z.left.obj.hom).trans
            ((CostructuredArrow.w Z.hom.hom).symm.trans (Category.assoc _ _ _).symm))))
      (ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (Category.id_comp _))))
    (fun _ ↦ Over.OverMorphism.ext (ObjectProperty.hom_ext _
      (CostructuredArrow.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))))

/-- For an étale morphism `f : Y ⟶ X`, the charts of `Y` over a chart `V` are the charts of `X` over
`V`. -/
noncomputable def postcompOverEquivalence (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (V : SmallEtale B S hS Y.1) :
    Over V ≌ Over ((smallEtalePostcomp B S hS f hf).obj V) :=
  CategoryTheory.Equivalence.mk (Over.post (X := V) (smallEtalePostcomp B S hS f hf))
    (postcompOverInverse B S hS f hf V) (postcompOverUnitIso B S hS f hf V)
    (postcompOverCounitIso B S hS f hf V)

/-- Composition with `f` is an equivalence from the charts of `Y` over `V` to those of `X` over `V`.
-/
instance isEquivalence_overPostcomp (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (V : SmallEtale B S hS Y.1) :
    (Over.post (X := V) (smallEtalePostcomp B S hS f hf)).IsEquivalence :=
  (postcompOverEquivalence B S hS f hf V).isEquivalence_functor

/-- The functor `postcompOverInverse` is an equivalence. -/
instance isEquivalence_postcompOverInverse (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (V : SmallEtale B S hS Y.1) : (postcompOverInverse B S hS f hf V).IsEquivalence :=
  (postcompOverEquivalence B S hS f hf V).isEquivalence_inverse

/-- Composition with an étale morphism preserves coverings of charts. -/
theorem coverPreserving_smallEtalePostcomp (f : Y ⟶ X) (hf : IsEtale B S hS f.hom) :
    CoverPreserving (topology B S hS Y.1) (topology B S hS X.1)
      (smallEtalePostcomp B S hS f hf) := by
  refine coverPreserving_of_generators _ (precoverage B S hS Y.1) _ ?_
  intro A R hR
  have h := precoverage_le_comap_smallEtalePostcomp B S hS f hf A hR
  rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff] at h
  rwa [← Sieve.generate_map_eq_functorPushforward]

/-- Composition with `f` preserves coverings of charts over `V`. -/
theorem coverPreserving_overPostcomp (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (V : SmallEtale B S hS Y.1) :
    CoverPreserving ((topology B S hS Y.1).over V)
      ((topology B S hS X.1).over ((smallEtalePostcomp B S hS f hf).obj V))
      (Over.post (X := V) (smallEtalePostcomp B S hS f hf)) :=
  (coverPreserving_smallEtalePostcomp B S hS f hf).overPost V

/-- The functor `postcompOverInverse` preserves coverings. -/
theorem coverPreserving_postcompOverInverse (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (V : SmallEtale B S hS Y.1) :
    CoverPreserving ((topology B S hS X.1).over ((smallEtalePostcomp B S hS f hf).obj V))
      ((topology B S hS Y.1).over V) (postcompOverInverse B S hS f hf V) := by
  rw [over_topology_eq B S hS X.1 ((smallEtalePostcomp B S hS f hf).obj V)]
  refine coverPreserving_of_generators _ _ _ ?_
  intro A R hR
  rw [← Sieve.generate_map_eq_functorPushforward, over_topology_eq B S hS Y.1 V]
  refine Precoverage.generate_mem_toGrothendieck ?_
  simp only [Precoverage.mem_comap_iff, precoverage_eq_comap, ← Presieve.map_functor_comp] at hR ⊢
  exact hR

/-- Composition with `f` is continuous on the charts over `V`. -/
instance isContinuous_overPostcomp (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (V : SmallEtale B S hS Y.1) :
    (Over.post (X := V) (smallEtalePostcomp B S hS f hf)).IsContinuous
      ((topology B S hS Y.1).over V)
      ((topology B S hS X.1).over ((smallEtalePostcomp B S hS f hf).obj V)) := by
  have : (Over.post (X := V) (smallEtalePostcomp B S hS f hf)).IsRightAdjoint :=
    (postcompOverEquivalence B S hS f hf V).symm.isRightAdjoint_inverse
  exact Functor.isContinuous_iff_coverPreserving.2 (coverPreserving_overPostcomp B S hS f hf V)

/-- The functor `postcompOverInverse` is continuous. -/
instance isContinuous_postcompOverInverse (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (V : SmallEtale B S hS Y.1) :
    (postcompOverInverse B S hS f hf V).IsContinuous
      ((topology B S hS X.1).over ((smallEtalePostcomp B S hS f hf).obj V))
      ((topology B S hS Y.1).over V) := by
  have : (postcompOverInverse B S hS f hf V).IsRightAdjoint :=
    (postcompOverEquivalence B S hS f hf V).isRightAdjoint_inverse
  exact Functor.isContinuous_iff_coverPreserving.2
    (coverPreserving_postcompOverInverse B S hS f hf V)

/-- Composition with `f` is cocontinuous on the charts over `V`. -/
theorem isCocontinuous_overPostcomp (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (V : SmallEtale B S hS Y.1) :
    (postcompOverEquivalence B S hS f hf V).functor.IsCocontinuous
      ((topology B S hS Y.1).over V)
      ((topology B S hS X.1).over ((smallEtalePostcomp B S hS f hf).obj V)) :=
  ((postcompOverEquivalence B S hS f hf V).toAdjunction.isCocontinuous_iff_coverPreserving
    ((topology B S hS Y.1).over V)
    ((topology B S hS X.1).over ((smallEtalePostcomp B S hS f hf).obj V))).2
    (coverPreserving_postcompOverInverse B S hS f hf V)

/-- The charts of `Y` over `V` whose composition with `f` lies in a covering sieve of `V` in `X`
form a covering sieve. -/
theorem smallEtalePostcomp_cover_lift (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (V : SmallEtale B S hS Y.1)
    (Sv : Sieve ((smallEtalePostcomp B S hS f hf).obj V))
    (hSv : Sv ∈ topology B S hS X.1 ((smallEtalePostcomp B S hS f hf).obj V)) :
    Sv.functorPullback (smallEtalePostcomp B S hS f hf) ∈ topology B S hS Y.1 V := by
  have hΦ := isCocontinuous_overPostcomp B S hS f hf V
  have hcomp : ((postcompOverEquivalence B S hS f hf V).functor ⋙
      Over.forget ((smallEtalePostcomp B S hS f hf).obj V)).IsCocontinuous
      ((topology B S hS Y.1).over V) (topology B S hS X.1) :=
    isCocontinuous_comp _ _ _
      ((topology B S hS X.1).over ((smallEtalePostcomp B S hS f hf).obj V))
  have h1 := Functor.cover_lift ((postcompOverEquivalence B S hS f hf V).functor ⋙
    Over.forget ((smallEtalePostcomp B S hS f hf).obj V))
    ((topology B S hS Y.1).over V) (topology B S hS X.1)
    (U := Over.mk (𝟙 V)) hSv
  rw [GrothendieckTopology.mem_over_iff] at h1
  refine (topology B S hS Y.1).superset_covering ?_ h1
  intro W g hg
  rw [Sieve.overEquiv_iff] at hg
  exact hg

end AlgebraicGeometry.Space.SmallEtale

end
