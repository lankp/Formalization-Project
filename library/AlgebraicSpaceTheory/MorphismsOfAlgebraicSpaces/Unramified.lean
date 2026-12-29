/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Unramified.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDiagonalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedQuasiFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.Etale.FpqcDescentApplication.OpenImmersion
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal

/-!
# Permanence properties of unramified morphisms of algebraic spaces

Unramifiedness of a morphism of algebraic spaces over a scheme `S`, in the sense of
Tag 03ZH, is the condition of Tag 03MJ that the underlying scheme morphism of every
commuting square of étale scheme charts be unramified. This file proves that the class of
such morphisms is stable under composition, under base change and under cancellation on the
right, compares it with G-unramifiedness, deduces local quasi-finiteness, and characterizes
unramifiedness among morphisms locally of finite type by the relative diagonal being an open
immersion.

Every one of those statements is the corresponding statement about unramified morphisms of
*schemes*, transported along the chart condition. What makes the transport possible is that
unramifiedness of scheme morphisms is étale local on the source and target in the sense of
Tag 04QZ, which is `AlgebraicGeometry.unramified_isEtaleLocalOnSourceAndTarget` in
`library/SchemeTheory/Descent/EtaleLocal/UnramifiedLocalAtSource.lean`.

## Main results

* `AlgebraicGeometry.Space.isUnramified_of_isOpenImmersion_pullbackDiagonal`: **Stacks 05W1**,
  the converse direction; the forward direction is
  `AlgebraicGeometry.Space.isOpenImmersion_diagonal_of_isUnramified`.

## Implementation notes

Inside the namespace `AlgebraicGeometry.Space` the scheme-morphism classes are written
`_root_.AlgebraicGeometry.Unramified` and `_root_.AlgebraicGeometry.GUnramified`, as in
`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Spaces/Unramified.lean`, because the
unqualified names would
be read in the `Space` namespace.

No algebraic-space hypothesis is needed for Tag 04G1 or Tag 05W0: both are implications
between chart conditions, proved chart by chart, so they hold for arbitrary morphisms of
presheaves on the big fppf site. Tags 03ZI, 03ZJ, 06CQ and 06G6 do need them, because they
pass through the comparison of the every-chart condition with the one-surjective-chart
condition of Tag 03MJ, which takes atlases of the spaces involved.

Tag 05W1 is the one statement here which is not a chart-by-chart transport, because its two
sides live on different morphisms: the relative diagonal of `f` is a morphism of algebraic
spaces whose charts are not charts of `f`. What makes it work is that the relative diagonal is
relatively representable (part (1) of Tag 03HK), so that the every-chart condition of Tag 03MJ
for it is the plain relative morphism property, and that a commuting square of étale charts of
`f` produces one of its relative diagonal, namely the relative diagonal of the morphism of the
site on top of the square mapping to the fibre product of `f` with itself. That chart is
`AlgebraicGeometry.Space.diagonalChartMap`.

Tag 06CQ is reduced to the fact that an immersion of *schemes* is unramified, and that in turn
is Tag 02HE again: an immersion is a monomorphism, so its relative diagonal is an isomorphism
and hence an open immersion, which makes it formally unramified, and it is locally of finite
type. The source argues instead through the factorization of an immersion into a closed
immersion followed by an open immersion; the monomorphism argument needs neither factor.

## References

* [Stacks Project, Tag 02GE](https://stacks.math.columbia.edu/tag/02GE)
* [Stacks Project, Tag 02GG](https://stacks.math.columbia.edu/tag/02GG)
* [Stacks Project, Tag 02HE](https://stacks.math.columbia.edu/tag/02HE)
* [Stacks Project, Tag 02LC](https://stacks.math.columbia.edu/tag/02LC)
* [Stacks Project, Tag 02X1](https://stacks.math.columbia.edu/tag/02X1)
* [Stacks Project, Tag 03FS](https://stacks.math.columbia.edu/tag/03FS)
* [Stacks Project, Tag 03FV](https://stacks.math.columbia.edu/tag/03FV)
* [Stacks Project, Tag 03HK](https://stacks.math.columbia.edu/tag/03HK)
* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
* [Stacks Project, Tag 03ZH](https://stacks.math.columbia.edu/tag/03ZH)
* [Stacks Project, Tag 03ZI](https://stacks.math.columbia.edu/tag/03ZI)
* [Stacks Project, Tag 03ZJ](https://stacks.math.columbia.edu/tag/03ZJ)
* [Stacks Project, Tag 03ZK](https://stacks.math.columbia.edu/tag/03ZK)
* [Stacks Project, Tag 04G1](https://stacks.math.columbia.edu/tag/04G1)
* [Stacks Project, Tag 04QZ](https://stacks.math.columbia.edu/tag/04QZ)
* [Stacks Project, Tag 05W0](https://stacks.math.columbia.edu/tag/05W0)
* [Stacks Project, Tag 05W1](https://stacks.math.columbia.edu/tag/05W1)
* [Stacks Project, Tag 05W2](https://stacks.math.columbia.edu/tag/05W2)
* [Stacks Project, Tag 06CQ](https://stacks.math.columbia.edu/tag/06CQ)
* [Stacks Project, Tag 06G6](https://stacks.math.columbia.edu/tag/06G6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u u₁ v₁ u₂ v₂

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Pullbacks of presheaves on `BigFppfOver B S hS`, given directly: instance search for them
times out under Lean v4.35.0. -/
local instance (priority := high) hasPullbacks_presheaf_Unramified :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  Limits.functorCategoryHasLimitsOfShape

local instance (priority := high) hasPullback_presheaf_Unramified
    {X' Y' Z' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X' ⟶ Z') (g : Y' ⟶ Z') :
    HasLimit (cospan f g) :=
  (hasPullbacks_presheaf_Unramified B S hS).has_limit _

/-! ### The relative diagonal -/

/-- If the morphism of representables induced by `α` is étale, then so is the morphism of
schemes underlying `α`. -/
private theorem etale_map_of_isEtale_yoneda_map {U V : BigFppfOver B S hS} (α : U ⟶ V)
    (h : IsEtale B S hS (yoneda.map α)) :
    _root_.AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map α) := by
  let _ := isMultiplicative_presheaf_etale B S hS
  have hmap := h U (𝟙 _) (MorphismProperty.id_mem _ _)
  simp only [Category.id_comp] at hmap
  exact MorphismProperty.of_relative_map
    (P := MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) hmap

/-- Étaleness of a morphism of algebraic spaces over `S` which is relatively representable is
étaleness of each of its represented base changes.

Étaleness of scheme morphisms is étale local on the source and target, stable under base
change and local on the base for the fppf topology, so the every-chart condition of
[Stacks Project, Tag 03MJ] for a relatively representable morphism is exactly the relative
morphism property. The every-chart condition follows from the chart condition defining
`AlgebraicGeometry.Space.IsEtale` by [Stacks Project, Tag 03FV]: the morphism of charts is a
morphism over the target, both of whose legs are étale. -/
private theorem presheaf_etale_of_relativelyRepresentable (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f) (hf : IsEtale B S hS f) :
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f := by
  let _ := _root_.AlgebraicGeometry.Etale.etale_isStableUnderBaseChange.{u}
  let P := (MorphismProperty.inverseImage
    (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf
  let _ := isMultiplicative_presheaf_etale B S hS
  refine (holdsOnEveryEtaleChart_iff_relative B S hS
    (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
    _root_.AlgebraicGeometry.etale_isEtaleLocalOnSourceAndTarget hX hY f hrep).mp ?_
  intro U V a b α ha hb heq
  exact etale_map_of_isEtale_yoneda_map B S hS α
    (isEtale_of_isEtale_over B S hS (isAlgebraicSpace_yoneda B S hS U)
      (isAlgebraicSpace_yoneda B S hS V) hY (yoneda.map α) (a ≫ f) b
      (isEtale_comp B S hS (isEtale_of_presheaf_etale B S hS ha) hf)
      (isEtale_of_presheaf_etale B S hS hb) heq)

/-- The relative diagonal of an étale chart of an algebraic space over `S` is étale.

The chart is étale after every represented base change, hence so are the two projections of
its fibre product with itself and their common composite with the chart; the relative
diagonal is a morphism over that composite with étale legs, so
[Stacks Project, Tag 03FV] applies. -/
private theorem isEtale_pullbackDiagonal_of_presheaf_etale
    (hY : IsAlgebraicSpace B S hS Y) (V : BigFppfOver B S hS) (v : yoneda.obj V ⟶ Y)
    (hv : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf v) :
    IsEtale B S hS (pullback.diagonal v) := by
  let P := (MorphismProperty.inverseImage
    (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf
  let _ := isMultiplicative_presheaf_etale B S hS
  let _ : P.IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have hcomp : P (pullback.fst v v ≫ v) :=
    P.comp_mem (pullback.fst v v) v (P.pullback_fst v v hv) hv
  exact isEtale_of_isEtale_over B S hS (isAlgebraicSpace_yoneda B S hS V)
    (isAlgebraicSpace_pullback B S hS v v (isAlgebraicSpace_yoneda B S hS V)
      (isAlgebraicSpace_yoneda B S hS V) hY)
    hY (pullback.diagonal v) v (pullback.fst v v ≫ v) (isEtale_of_presheaf_etale B S hS hv)
    (isEtale_of_presheaf_etale B S hS hcomp) (by simp)

/-- A functor preserving fibre products carries the relative diagonal of a morphism to the
relative diagonal of its image, up to the comparison isomorphism of fibre products. -/
private theorem map_pullbackDiagonal {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
    {D : Type u₂} [Category.{v₂} D] [HasPullbacks D] (F : C ⥤ D)
    [PreservesLimitsOfShape WalkingCospan F] {U V : C} (α : U ⟶ V) :
    F.map (pullback.diagonal α) ≫ (PreservesPullback.iso F α α).hom =
      pullback.diagonal (F.map α) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, PreservesPullback.iso_hom_fst, ← F.map_comp,
      pullback.diagonal_fst, F.map_id]
  · simp only [Category.assoc, PreservesPullback.iso_hom_snd, ← F.map_comp,
      pullback.diagonal_snd, F.map_id]

/-- The relative diagonal of a morphism of the big fppf site of `S` and the relative diagonal
of the underlying morphism of schemes are open immersions together: the functor to schemes
preserves fibre products, so the two differ by the comparison isomorphism. -/
private theorem isOpenImmersion_diagonal_map_iff {U V : BigFppfOver B S hS} (α : U ⟶ V) :
    _root_.AlgebraicGeometry.IsOpenImmersion
        (pullback.diagonal ((BigFppfOver.toScheme B S hS).map α)) ↔
      _root_.AlgebraicGeometry.IsOpenImmersion
        ((BigFppfOver.toScheme B S hS).map (pullback.diagonal α)) := by
  let _ := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  rw [← map_pullbackDiagonal (BigFppfOver.toScheme B S hS) α]
  exact MorphismProperty.cancel_right_of_respectsIso
    @_root_.AlgebraicGeometry.IsOpenImmersion _ _

/-- The chart of the relative diagonal of `f : X ⟶ Y` cut out by a commuting square of charts
`p` of `X` over `q` of `Y`: the fibre product of the morphism `α` of the site with itself maps
to the fibre product of `f` with itself. -/
private noncomputable def diagonalChartMap (f : X ⟶ Y) {U V : BigFppfOver B S hS}
    (p : yoneda.obj U ⟶ X) (q : yoneda.obj V ⟶ Y) (α : U ⟶ V)
    (h : p ≫ f = yoneda.map α ≫ q) :
    yoneda.obj (pullback α α) ⟶ pullback f f :=
  pullback.lift (yoneda.map (pullback.fst α α) ≫ p) (yoneda.map (pullback.snd α α) ≫ p)
    (by
      calc (yoneda.map (pullback.fst α α) ≫ p) ≫ f
          = yoneda.map (pullback.fst α α) ≫ yoneda.map α ≫ q := by
            rw [Category.assoc, h]
        _ = yoneda.map (pullback.snd α α) ≫ yoneda.map α ≫ q := by
            rw [← Category.assoc, ← Category.assoc, ← yoneda.map_comp, ← yoneda.map_comp,
              pullback.condition]
        _ = (yoneda.map (pullback.snd α α) ≫ p) ≫ f := by rw [Category.assoc, h])

/-- The chart of the relative diagonal is étale after every represented base change.

It factors as the comparison isomorphism of fibre products, the base change of the relative
diagonal of the chart `q` of the target, and the base change of the chart `p` of the source
along `f`; all three are étale after every represented base change. -/
private theorem presheaf_etale_diagonalChartMap (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    {U V : BigFppfOver B S hS} (p : yoneda.obj U ⟶ X) (q : yoneda.obj V ⟶ Y) (α : U ⟶ V)
    (h : p ≫ f = yoneda.map α ≫ q)
    (hp : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf p)
    (hq : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q) :
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (diagonalChartMap B S hS f p q α h) := by
  let P := (MorphismProperty.inverseImage
    (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf
  let _ := isMultiplicative_presheaf_etale B S hS
  let _ : P.IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have hd : P (pullback.diagonal q) :=
    presheaf_etale_of_relativelyRepresentable B S hS (isAlgebraicSpace_yoneda B S hS V)
      (isAlgebraicSpace_pullback B S hS q q (isAlgebraicSpace_yoneda B S hS V)
        (isAlgebraicSpace_yoneda B S hS V) hY)
      (pullback.diagonal q) (relativelyRepresentable_pullbackDiagonal B S hS q
        (isAlgebraicSpace_yoneda B S hS V))
      (isEtale_pullbackDiagonal_of_presheaf_etale B S hS hY V q hq)
  have heq : (PreservesPullback.iso yoneda α α).hom ≫
      pullback.map (yoneda.map α) (yoneda.map α) (yoneda.map α ≫ q) (yoneda.map α ≫ q)
          (𝟙 _) (𝟙 _) q (Category.id_comp _).symm (Category.id_comp _).symm ≫
        (pullback.congrHom h.symm h.symm).hom ≫
          pullback.map (p ≫ f) (p ≫ f) f f p p (𝟙 Y) (by simp) (by simp) =
      diagonalChartMap B S hS f p q α h := by
    apply pullback.hom_ext
    · simp only [diagonalChartMap, pullback.congrHom_hom, pullback.map, Category.assoc,
        pullback.lift_fst_assoc, pullback.lift_fst, Category.comp_id]
      rw [← Category.assoc, PreservesPullback.iso_hom_fst]
    · simp only [diagonalChartMap, pullback.congrHom_hom, pullback.map, Category.assoc,
        pullback.lift_snd_assoc, pullback.lift_snd, Category.comp_id]
      rw [← Category.assoc, PreservesPullback.iso_hom_snd]
  rw [← heq]
  exact P.comp_mem _ _ (P.of_isIso _)
    (P.comp_mem _ _ (P.of_isPullback (pullback_map_diagonal_isPullback
        (yoneda.map α) (yoneda.map α) q) hd)
      (P.comp_mem _ _ (P.of_isIso _) (P.pullbackMap hp hp (by simp) (by simp))))

/-- The square exhibiting the chart of the relative diagonal as a chart: the relative diagonal
of the morphism `α` of the site sits over the relative diagonal of `f`. -/
private theorem diagonalChartMap_comm (f : X ⟶ Y) {U V : BigFppfOver B S hS}
    (p : yoneda.obj U ⟶ X) (q : yoneda.obj V ⟶ Y) (α : U ⟶ V)
    (h : p ≫ f = yoneda.map α ≫ q) :
    yoneda.map (pullback.diagonal α) ≫ diagonalChartMap B S hS f p q α h =
      p ≫ pullback.diagonal f := by
  apply pullback.hom_ext
  · dsimp [diagonalChartMap]
    rw [Category.assoc, pullback.lift_fst]
    simp only [← Category.assoc, ← yoneda.map_comp, pullback.diagonal_fst, yoneda.map_id,
      Category.id_comp]
    rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
  · dsimp [diagonalChartMap]
    rw [Category.assoc, pullback.lift_snd]
    simp only [← Category.assoc, ← yoneda.map_comp, pullback.diagonal_snd, yoneda.map_id,
      Category.id_comp]
    rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]

/-- A commuting square of surjective étale charts of a morphism of algebraic spaces over `S`,
with the chart of the target an atlas: an atlas of the target lifts through the morphism by
[Stacks Project, Tag 02X1]. -/
private theorem exists_etale_chart_square (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    ∃ (U V : BigFppfOver B S hS) (p : yoneda.obj U ⟶ X) (q : yoneda.obj V ⟶ Y) (α : U ⟶ V),
      p ≫ f = yoneda.map α ≫ q ∧
      (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf p ∧
      (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf p ∧
      (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf q := by
  obtain ⟨V, q, hqSurj, hqEtale⟩ := hY.exists_atlas
  obtain ⟨U, p, α, h, hpSurj, hpEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hX hY f V q hqSurj hqEtale
  exact ⟨U, V, p, q, α, h, hpSurj, hpEtale, hqEtale⟩

/-- **Stacks 05W1, part (2).** A morphism of algebraic spaces over `S` which is locally of
finite type and whose relative diagonal is an open immersion is unramified.

On a commuting square of surjective étale charts the relative diagonal of the morphism `α` of
the site sits over the relative diagonal of `f`, which is étale after every represented base
change because it is an open immersion after every such base change. Both legs of that square
are therefore étale, so the relative diagonal of `α` is étale by
[Stacks Project, Tag 03FV]; it is also a split monomorphism, hence universally injective, so
it is an open immersion by [Stacks Project, Tag 02LC]. Now `α` is unramified by
[Stacks Project, Tag 02GE], and one surjective étale square suffices by
[Stacks Project, Tag 03MJ]. -/
@[stacks 05W1 "part (2)"]
theorem isUnramified_of_isOpenImmersion_pullbackDiagonal (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hft : IsLocallyOfFiniteType B S hS f)
    (hdiag : IsOpenImmersion B S hS (pullback.diagonal f)) :
    IsUnramified B S hS f := by
  obtain ⟨U, V, p, q, α, h, hpSurj, hpEtale, hqEtale⟩ :=
    exists_etale_chart_square B S hS hX hY f
  set T := BigFppfOver.toScheme B S hS
  let P := (MorphismProperty.inverseImage
    (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf
  let _ := isMultiplicative_presheaf_etale B S hS
  let _ : _root_.AlgebraicGeometry.LocallyOfFiniteType (T.map α) :=
    hft U V p q α hpEtale hqEtale h.symm
  have hdiagEtale : P (pullback.diagonal f) :=
    MorphismProperty.relative_monotone (F := yoneda)
      (P := MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u}) T)
      (P' := MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u}) T)
      (by
        intro A C g hg
        have : _root_.AlgebraicGeometry.IsOpenImmersion (T.map g) := hg
        change _root_.AlgebraicGeometry.Etale (T.map g)
        infer_instance) _ hdiag
  have hbEtale := presheaf_etale_diagonalChartMap B S hS hY f p q α h hpEtale hqEtale
  have hMapSpace : IsEtale B S hS (yoneda.map (pullback.diagonal α)) :=
    isEtale_of_isEtale_over B S hS (isAlgebraicSpace_yoneda B S hS U)
      (isAlgebraicSpace_yoneda B S hS (pullback α α))
      (isAlgebraicSpace_pullback B S hS f f hX hX hY)
      (yoneda.map (pullback.diagonal α)) (p ≫ pullback.diagonal f)
      (diagonalChartMap B S hS f p q α h)
      (isEtale_of_presheaf_etale B S hS (P.comp_mem p _ hpEtale hdiagEtale))
      (isEtale_of_presheaf_etale B S hS hbEtale)
      (diagonalChartMap_comm B S hS f p q α h)
  let _ := etale_map_of_isEtale_yoneda_map B S hS (pullback.diagonal α) hMapSpace
  let _ : IsSplitMono (T.map (pullback.diagonal α)) :=
    ⟨⟨⟨T.map (pullback.fst α α), by rw [← T.map_comp, pullback.diagonal_fst, T.map_id]⟩⟩⟩
  let _ : _root_.AlgebraicGeometry.IsOpenImmersion (pullback.diagonal (T.map α)) :=
    (isOpenImmersion_diagonal_map_iff B S hS α).mpr
      (_root_.AlgebraicGeometry.isOpenImmersion_of_etale_universallyInjective
        (T.map (pullback.diagonal α)))
  exact (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS
    (@_root_.AlgebraicGeometry.Unramified.{u} : MorphismProperty Scheme.{u})
    unramified_isEtaleLocalOnSourceAndTarget hX hY f).2
      ⟨U, V, p, q, α, hpEtale, hqEtale, hpSurj, h.symm,
        _root_.AlgebraicGeometry.Unramified.of_isOpenImmersion_diagonal (T.map α)⟩

end Space

end AlgebraicGeometry

end
