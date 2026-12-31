/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NormalizationChartObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.HomOfCompEq
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NormalizationContains
public import SchemeTheory.MorphismsOfSchemes.Normalization.FunctorialComposition

/-!
# The normalizations of the charts of a morphism

Let $p \colon X_W \to W$ be a quasi-compact, quasi-separated morphism of the big fppf category over
`S`. Its relative normalization is an object of the category, with morphisms from $X_W$ and to `W`,
functorial in `p`.

## Main definitions

* `AlgebraicGeometry.Space.chartNorm`: the relative normalization of `p`.
* `AlgebraicGeometry.Space.chartNormProj`, `AlgebraicGeometry.Space.chartNormUnit`: the morphisms to
  `W` and from $X_W$.
* `AlgebraicGeometry.Space.chartNormMap`: the morphism of normalizations of a commutative square.

## Main results

* `AlgebraicGeometry.Space.chartNorm_hom_ext`: a morphism of normalizations is determined by its
  compatibility with the morphisms from $X_W$ and to `W`.
* `AlgebraicGeometry.Space.isPullback_toScheme_map_chartNormMap_of_smooth`: normalization commutes
  with smooth base change.

## References

* [Stacks Project, Tag 035J](https://stacks.math.columbia.edu/tag/035J)
* [Stacks Project, Tag 03GV](https://stacks.math.columbia.edu/tag/03GV)
* [Stacks Project, Tag 0ABP](https://stacks.math.columbia.edu/tag/0ABP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The normalization of a chart -/

variable {W₁ W₂ W₃ XW₁ XW₂ XW₃ : BigFppfOver B S hS}

/-- The relative normalization of a morphism of the big fppf category over `S`, as an object of the
category. -/
def chartNorm (p₁ : XW₁ ⟶ W₁)
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map p₁)]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map p₁)] :
    BigFppfOver B S hS :=
  siteObject B S hS (contains_normalization B S hS XW₁ W₁ p₁)
    (((BigFppfOver.toScheme B S hS).map p₁).fromNormalization ≫ B.inclusion.map W₁.hom)

variable (p₁ : XW₁ ⟶ W₁) (p₂ : XW₂ ⟶ W₂) (p₃ : XW₃ ⟶ W₃)
  [QuasiCompact ((BigFppfOver.toScheme B S hS).map p₁)]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map p₁)]
  [QuasiCompact ((BigFppfOver.toScheme B S hS).map p₂)]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map p₂)]
  [QuasiCompact ((BigFppfOver.toScheme B S hS).map p₃)]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map p₃)]

/-- The normalization morphism of a chart. -/
def chartNormProj : chartNorm B S hS p₁ ⟶ W₁ :=
  BigFppfOver.homOfCompEq B S hS (((BigFppfOver.toScheme B S hS).map p₁).fromNormalization) rfl

/-- The morphism of schemes of the normalization morphism of a chart. -/
lemma toScheme_map_chartNormProj :
    (BigFppfOver.toScheme B S hS).map (chartNormProj B S hS p₁) =
      ((BigFppfOver.toScheme B S hS).map p₁).fromNormalization :=
  BigFppfOver.toScheme_map_homOfCompEq B S hS _ _

/-- The morphism from the source of a chart to its normalization commutes with the morphisms to `S`.
-/
lemma toNormalization_comp_structure :
    ((BigFppfOver.toScheme B S hS).map p₁).toNormalization ≫
        (((BigFppfOver.toScheme B S hS).map p₁).fromNormalization ≫
          B.inclusion.map W₁.hom) =
      B.inclusion.map XW₁.hom := by
  rw [← Category.assoc, Scheme.Hom.toNormalization_fromNormalization,
    toScheme_map_comp_inclusion_hom]

/-- The morphism from the source of a chart to its normalization. -/
def chartNormUnit : XW₁ ⟶ chartNorm B S hS p₁ :=
  BigFppfOver.homOfCompEq B S hS (((BigFppfOver.toScheme B S hS).map p₁).toNormalization)
    (toNormalization_comp_structure B S hS p₁)

/-- The morphism of schemes of the morphism from the source of a chart to its normalization. -/
lemma toScheme_map_chartNormUnit :
    (BigFppfOver.toScheme B S hS).map (chartNormUnit B S hS p₁) =
      ((BigFppfOver.toScheme B S hS).map p₁).toNormalization :=
  BigFppfOver.toScheme_map_homOfCompEq B S hS _ _

/-- The composite of the two morphisms of the normalization of a chart is the chart. -/
lemma chartNormUnit_comp_chartNormProj :
    chartNormUnit B S hS p₁ ≫ chartNormProj B S hS p₁ = p₁ := by
  refine (BigFppfOver.toScheme B S hS).map_injective ?_
  rw [Functor.map_comp, toScheme_map_chartNormUnit, toScheme_map_chartNormProj]
  exact Scheme.Hom.toNormalization_fromNormalization _

/-! ### The transition morphism of a morphism of charts -/

omit [QuasiCompact ((BigFppfOver.toScheme B S hS).map p₁)]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map p₁)]
  [QuasiCompact ((BigFppfOver.toScheme B S hS).map p₂)]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map p₂)] in
/-- A commutative square of charts gives one of schemes. -/
lemma toScheme_map_sq (k : W₂ ⟶ W₁) (κ : XW₂ ⟶ XW₁) (sq : κ ≫ p₁ = p₂ ≫ k) :
    (BigFppfOver.toScheme B S hS).map κ ≫ (BigFppfOver.toScheme B S hS).map p₁ =
      (BigFppfOver.toScheme B S hS).map p₂ ≫ (BigFppfOver.toScheme B S hS).map k := by
  rw [← Functor.map_comp, ← Functor.map_comp, sq]

/-- The morphism of relative normalizations of a commutative square of charts commutes with the
morphisms to `S`. -/
lemma normalizationMap_comp_structure (k : W₂ ⟶ W₁) (κ : XW₂ ⟶ XW₁)
    (sq : κ ≫ p₁ = p₂ ≫ k) :
    Scheme.Hom.normalizationMap ((BigFppfOver.toScheme B S hS).map p₁)
          ((BigFppfOver.toScheme B S hS).map p₂) ((BigFppfOver.toScheme B S hS).map κ)
          ((BigFppfOver.toScheme B S hS).map k)
          (toScheme_map_sq B S hS p₁ p₂ k κ sq) ≫
        (((BigFppfOver.toScheme B S hS).map p₁).fromNormalization ≫
          B.inclusion.map W₁.hom) =
      ((BigFppfOver.toScheme B S hS).map p₂).fromNormalization ≫ B.inclusion.map W₂.hom := by
  rw [← Category.assoc, Scheme.Hom.normalizationMap_fromNormalization, Category.assoc,
    toScheme_map_comp_inclusion_hom]

/-- The morphism of normalizations of a commutative square of charts [Stacks Project, Tag 035J]. -/
def chartNormMap (k : W₂ ⟶ W₁) (κ : XW₂ ⟶ XW₁) (sq : κ ≫ p₁ = p₂ ≫ k) :
    chartNorm B S hS p₂ ⟶ chartNorm B S hS p₁ :=
  BigFppfOver.homOfCompEq B S hS
    (Scheme.Hom.normalizationMap ((BigFppfOver.toScheme B S hS).map p₁)
      ((BigFppfOver.toScheme B S hS).map p₂) ((BigFppfOver.toScheme B S hS).map κ)
      ((BigFppfOver.toScheme B S hS).map k)
      (toScheme_map_sq B S hS p₁ p₂ k κ sq))
    (normalizationMap_comp_structure B S hS p₁ p₂ k κ sq)

/-- The morphism of schemes of the morphism of normalizations. -/
lemma toScheme_map_chartNormMap (k : W₂ ⟶ W₁) (κ : XW₂ ⟶ XW₁) (sq : κ ≫ p₁ = p₂ ≫ k) :
    (BigFppfOver.toScheme B S hS).map (chartNormMap B S hS p₁ p₂ k κ sq) =
      Scheme.Hom.normalizationMap ((BigFppfOver.toScheme B S hS).map p₁)
        ((BigFppfOver.toScheme B S hS).map p₂) ((BigFppfOver.toScheme B S hS).map κ)
        ((BigFppfOver.toScheme B S hS).map k)
        (toScheme_map_sq B S hS p₁ p₂ k κ sq) :=
  BigFppfOver.toScheme_map_homOfCompEq B S hS _ _

/-- The morphism of normalizations commutes with the morphisms from the sources of the charts. -/
lemma chartNormUnit_comp_chartNormMap (k : W₂ ⟶ W₁) (κ : XW₂ ⟶ XW₁) (sq : κ ≫ p₁ = p₂ ≫ k) :
    chartNormUnit B S hS p₂ ≫ chartNormMap B S hS p₁ p₂ k κ sq =
      κ ≫ chartNormUnit B S hS p₁ := by
  refine (BigFppfOver.toScheme B S hS).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, toScheme_map_chartNormUnit, toScheme_map_chartNormMap,
    toScheme_map_chartNormUnit]
  exact Scheme.Hom.toNormalization_normalizationMap _ _ _ _ _

/-- The morphism of normalizations commutes with the normalization morphisms. -/
lemma chartNormMap_comp_chartNormProj (k : W₂ ⟶ W₁) (κ : XW₂ ⟶ XW₁) (sq : κ ≫ p₁ = p₂ ≫ k) :
    chartNormMap B S hS p₁ p₂ k κ sq ≫ chartNormProj B S hS p₁ =
      chartNormProj B S hS p₂ ≫ k := by
  refine (BigFppfOver.toScheme B S hS).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, toScheme_map_chartNormMap, toScheme_map_chartNormProj,
    toScheme_map_chartNormProj]
  exact Scheme.Hom.normalizationMap_fromNormalization _ _ _ _ _

/-- The morphisms of normalizations compose. -/
lemma chartNormMap_comp (k : W₂ ⟶ W₁) (κ : XW₂ ⟶ XW₁) (sq : κ ≫ p₁ = p₂ ≫ k)
    (k' : W₃ ⟶ W₂) (κ' : XW₃ ⟶ XW₂) (sq' : κ' ≫ p₂ = p₃ ≫ k') :
    chartNormMap B S hS p₂ p₃ k' κ' sq' ≫ chartNormMap B S hS p₁ p₂ k κ sq =
      chartNormMap B S hS p₁ p₃ (k' ≫ k) (κ' ≫ κ)
        (by rw [Category.assoc, sq, ← Category.assoc, sq', Category.assoc]) := by
  refine (BigFppfOver.toScheme B S hS).map_injective ?_
  rw [Functor.map_comp, toScheme_map_chartNormMap, toScheme_map_chartNormMap,
    toScheme_map_chartNormMap]
  exact Scheme.Hom.normalizationMap_comp _ _ _ _ _ _ _ _ _

/-- Two morphisms of normalizations of charts are equal if both commute with the morphisms from the
sources and with the normalization morphisms, over the same square of charts. -/
lemma chartNorm_hom_ext (k : W₂ ⟶ W₁) (κ : XW₂ ⟶ XW₁) (sq : κ ≫ p₁ = p₂ ≫ k)
    (h h' : chartNorm B S hS p₂ ⟶ chartNorm B S hS p₁)
    (hs : chartNormUnit B S hS p₂ ≫ h = κ ≫ chartNormUnit B S hS p₁)
    (ht : h ≫ chartNormProj B S hS p₁ = chartNormProj B S hS p₂ ≫ k)
    (hs' : chartNormUnit B S hS p₂ ≫ h' = κ ≫ chartNormUnit B S hS p₁)
    (ht' : h' ≫ chartNormProj B S hS p₁ = chartNormProj B S hS p₂ ≫ k) :
    h = h' := by
  have key : ∀ g : chartNorm B S hS p₂ ⟶ chartNorm B S hS p₁,
      chartNormUnit B S hS p₂ ≫ g = κ ≫ chartNormUnit B S hS p₁ →
      g ≫ chartNormProj B S hS p₁ = chartNormProj B S hS p₂ ≫ k →
      (BigFppfOver.toScheme B S hS).map g = (BigFppfOver.toScheme B S hS).map
        (chartNormMap B S hS p₁ p₂ k κ sq) := by
    intro g hs ht
    rw [toScheme_map_chartNormMap]
    have hs := congrArg (BigFppfOver.toScheme B S hS).map hs
    have ht := congrArg (BigFppfOver.toScheme B S hS).map ht
    rw [Functor.map_comp, Functor.map_comp, toScheme_map_chartNormUnit,
      toScheme_map_chartNormUnit] at hs
    rw [Functor.map_comp, Functor.map_comp, toScheme_map_chartNormProj,
      toScheme_map_chartNormProj] at ht
    exact Scheme.Hom.normalizationMap_unique _ _ _ _ _ _ hs ht
  exact (BigFppfOver.toScheme B S hS).map_injective ((key h hs ht).trans (key h' hs' ht').symm)

/-- If a morphism of charts has a section, then the morphism of normalizations of the section is a
section of the morphism of normalizations. -/
lemma chartNormMap_comp_eq_id (k : W₂ ⟶ W₁) (κ : XW₂ ⟶ XW₁) (sq : κ ≫ p₁ = p₂ ≫ k)
    (k' : W₁ ⟶ W₂) (κ' : XW₁ ⟶ XW₂) (sq' : κ' ≫ p₂ = p₁ ≫ k')
    (hk : k' ≫ k = 𝟙 W₁) (hκ : κ' ≫ κ = 𝟙 XW₁) :
    chartNormMap B S hS p₂ p₁ k' κ' sq' ≫ chartNormMap B S hS p₁ p₂ k κ sq =
      𝟙 (chartNorm B S hS p₁) := by
  refine chartNorm_hom_ext B S hS p₁ p₁ (𝟙 W₁) (𝟙 XW₁) (by simp) _ _ ?_ ?_ (by simp) (by simp)
  · rw [← Category.assoc, chartNormUnit_comp_chartNormMap, Category.assoc,
      chartNormUnit_comp_chartNormMap, ← Category.assoc, hκ]
  · rw [Category.assoc, chartNormMap_comp_chartNormProj, ← Category.assoc,
      chartNormMap_comp_chartNormProj, Category.assoc, hk]

/-! ### Smooth base change -/

/-- For a cartesian square of charts over a smooth morphism, the square of the normalizations is
cartesian [Stacks Project, Tag 03GV]. -/
lemma isPullback_toScheme_map_chartNormMap_of_smooth (k : W₂ ⟶ W₁) (κ : XW₂ ⟶ XW₁)
    (sq : κ ≫ p₁ = p₂ ≫ k) [Smooth ((BigFppfOver.toScheme B S hS).map k)]
    (hsq : IsPullback ((BigFppfOver.toScheme B S hS).map κ)
      ((BigFppfOver.toScheme B S hS).map p₂) ((BigFppfOver.toScheme B S hS).map p₁)
      ((BigFppfOver.toScheme B S hS).map k)) :
    IsPullback ((BigFppfOver.toScheme B S hS).map (chartNormMap B S hS p₁ p₂ k κ sq))
      ((BigFppfOver.toScheme B S hS).map (chartNormProj B S hS p₂))
      ((BigFppfOver.toScheme B S hS).map (chartNormProj B S hS p₁))
      ((BigFppfOver.toScheme B S hS).map k) := by
  rw [toScheme_map_chartNormMap, toScheme_map_chartNormProj, toScheme_map_chartNormProj]
  exact isPullback_normalizationMap_of_smooth ((BigFppfOver.toScheme B S hS).map p₁)
    ((BigFppfOver.toScheme B S hS).map k) hsq

/-- Let the normalization of a chart map to `N` over `Y`, with a cartesian square over the chart,
compatibly with the morphisms from `X`. Then the base change of `N` to the chart is a scheme
isomorphic to the relative normalization, compatibly with both morphisms. -/
theorem exists_chart_of_isPullback {X Y N : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (toNorm : X ⟶ N) (fromNorm : N ⟶ Y)
    {W XW : BigFppfOver B S hS} (w : yoneda.obj W ⟶ Y) (p : XW ⟶ W) (a : yoneda.obj XW ⟶ X)
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map p)]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map p)]
    (b : yoneda.obj (chartNorm B S hS p) ⟶ N)
    (hb : IsPullback b (yoneda.map (chartNormProj B S hS p)) fromNorm w)
    (hr : yoneda.map (chartNormUnit B S hS p) ≫ b = a ≫ toNorm) :
    ∃ (W' : BigFppfOver B S hS) (q : W' ⟶ W) (b' : yoneda.obj W' ⟶ N) (r : XW ⟶ W')
      (e : (BigFppfOver.toScheme B S hS).obj W' ≅
        ((BigFppfOver.toScheme B S hS).map p).normalization),
      IsPullback b' (yoneda.map q) fromNorm w ∧
      yoneda.map r ≫ b' = a ≫ toNorm ∧
      (BigFppfOver.toScheme B S hS).map r ≫ e.hom =
        ((BigFppfOver.toScheme B S hS).map p).toNormalization ∧
      e.hom ≫ ((BigFppfOver.toScheme B S hS).map p).fromNormalization =
        (BigFppfOver.toScheme B S hS).map q :=
  ⟨chartNorm B S hS p, chartNormProj B S hS p, b, chartNormUnit B S hS p, Iso.refl _, hb, hr,
    (Category.comp_id _).trans (toScheme_map_chartNormUnit B S hS p),
    (Category.id_comp _).trans (toScheme_map_chartNormProj B S hS p).symm⟩

end AlgebraicGeometry.Space

end
