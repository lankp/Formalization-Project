/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NormalizationChartFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NormalizationChartObject

/-!
# Base changes of a representable morphism to schemes, and their normalizations

Let $f \colon X \to Y$ be a representable morphism. For schemes $W_i$ over $Y$, a morphism $k \colon
W_2 \to W_1$ over $Y$ induces morphisms $W_2 \times_Y X \to W_1 \times_Y X$ and $N_2 \to N_1$, for
the normalizations $N_i$ of $W_i$ in $W_i \times_Y X$ ([Stacks, Tag 035J]). They are compatible with
composition, and the square of the second is cartesian for $k$ étale.

## Main definitions

* `AlgebraicGeometry.Space.NormalizationGluing.chartMap`: the morphism $W_2 \times_Y X \to W_1
  \times_Y X$.
* `AlgebraicGeometry.Space.NormalizationGluing.normChartMap`: the morphism $N_2 \to N_1$.

## Main results

* `AlgebraicGeometry.Space.NormalizationGluing.isPullback_chartMap`: the first square is cartesian.
* `AlgebraicGeometry.Space.NormalizationGluing.isPullback_normChartMap`: the second square is
  cartesian for $k$ étale.

## References

* [Stacks Project, Tag 035J](https://stacks.math.columbia.edu/tag/035J)
* [Stacks Project, Tag 03GV](https://stacks.math.columbia.edu/tag/03GV)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space.NormalizationGluing

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
  (hrep : yoneda.relativelyRepresentable f)
  {W₁ W₂ W₃ : BigFppfOver B S hS}

/-! ### The base changes -/

/-- The morphism $W_2 \times_Y X \to W_1 \times_Y X$ induced by a morphism $k \colon W_2 \to W_1$
over $Y$. -/
def chartMap {w₁ : yoneda.obj W₁ ⟶ Y} {w₂ : yoneda.obj W₂ ⟶ Y} (k : W₂ ⟶ W₁)
    (hk : yoneda.map k ≫ w₁ = w₂) : hrep.pullback w₂ ⟶ hrep.pullback w₁ :=
  hrep.lift (hrep.fst w₂) (hrep.snd w₂ ≫ k) (by
    rw [Functor.map_comp, Category.assoc, hk]
    exact (hrep.isPullback w₂).w)

/-- The induced morphism of the base changes commutes with the projections to $X$. -/
@[reassoc]
lemma yoneda_map_chartMap_comp_fst {w₁ : yoneda.obj W₁ ⟶ Y} {w₂ : yoneda.obj W₂ ⟶ Y}
    (k : W₂ ⟶ W₁) (hk : yoneda.map k ≫ w₁ = w₂) :
    yoneda.map (chartMap B S hS hrep k hk) ≫ hrep.fst w₁ = hrep.fst w₂ :=
  hrep.lift_fst _ _ _

/-- The induced morphism of the base changes lies over $k$. -/
@[reassoc]
lemma chartMap_comp_snd {w₁ : yoneda.obj W₁ ⟶ Y} {w₂ : yoneda.obj W₂ ⟶ Y}
    (k : W₂ ⟶ W₁) (hk : yoneda.map k ≫ w₁ = w₂) :
    chartMap B S hS hrep k hk ≫ hrep.snd w₁ = hrep.snd w₂ ≫ k :=
  hrep.lift_snd _ _ _

/-- A morphism $W_2 \times_Y X \to W_1 \times_Y X$ over $k$ and $X$ is the induced one. -/
lemma chartMap_unique {w₁ : yoneda.obj W₁ ⟶ Y} {w₂ : yoneda.obj W₂ ⟶ Y}
    (k : W₂ ⟶ W₁) (hk : yoneda.map k ≫ w₁ = w₂)
    (m : hrep.pullback w₂ ⟶ hrep.pullback w₁)
    (hm₁ : yoneda.map m ≫ hrep.fst w₁ = hrep.fst w₂)
    (hm₂ : m ≫ hrep.snd w₁ = hrep.snd w₂ ≫ k) :
    m = chartMap B S hS hrep k hk :=
  hrep.hom_ext
    (hm₁.trans (yoneda_map_chartMap_comp_fst B S hS hrep k hk).symm)
    (hm₂.trans (chartMap_comp_snd B S hS hrep k hk).symm)

/-- The identity induces the identity of the base change. -/
lemma chartMap_id (w₁ : yoneda.obj W₁ ⟶ Y) :
    chartMap B S hS hrep (𝟙 W₁) (by simp) = 𝟙 (hrep.pullback w₁) :=
  (chartMap_unique B S hS hrep (𝟙 W₁) (by simp) (𝟙 _) (by simp) (by simp)).symm

/-- The induced morphisms of the base changes are compatible with composition. -/
lemma chartMap_comp {w₁ : yoneda.obj W₁ ⟶ Y} {w₂ : yoneda.obj W₂ ⟶ Y}
    {w₃ : yoneda.obj W₃ ⟶ Y} (k : W₂ ⟶ W₁) (hk : yoneda.map k ≫ w₁ = w₂)
    (k' : W₃ ⟶ W₂) (hk' : yoneda.map k' ≫ w₂ = w₃) :
    chartMap B S hS hrep k' hk' ≫ chartMap B S hS hrep k hk =
      chartMap B S hS hrep (k' ≫ k) (by rw [Functor.map_comp, Category.assoc, hk, hk']) :=
  chartMap_unique B S hS hrep _ _ _
    (by rw [Functor.map_comp, Category.assoc, yoneda_map_chartMap_comp_fst,
      yoneda_map_chartMap_comp_fst])
    (by rw [Category.assoc, chartMap_comp_snd, chartMap_comp_snd_assoc])

/-- The square of $W_2 \times_Y X \to W_1 \times_Y X$ over $k$ is cartesian. -/
lemma isPullback_chartMap {w₁ : yoneda.obj W₁ ⟶ Y} {w₂ : yoneda.obj W₂ ⟶ Y}
    (k : W₂ ⟶ W₁) (hk : yoneda.map k ≫ w₁ = w₂) :
    IsPullback (chartMap B S hS hrep k hk) (hrep.snd w₂) (hrep.snd w₁) k := by
  refine IsPullback.of_map_of_faithful yoneda ?_
  refine IsPullback.of_right (h₁₂ := hrep.fst w₁) (v₁₃ := f) (h₂₂ := w₁) ?_ ?_ (hrep.isPullback w₁)
  · rw [yoneda_map_chartMap_comp_fst, hk]
    exact hrep.isPullback w₂
  · rw [← Functor.map_comp, ← Functor.map_comp, chartMap_comp_snd]

/-! ### The normalizations -/

/-- Equal morphisms $\kappa = \kappa'$ over $k$ induce equal morphisms of the normalizations. -/
lemma chartNormMap_congr_hom {V₁ V₂ XV₁ XV₂ : BigFppfOver B S hS} (q₁ : XV₁ ⟶ V₁)
    (q₂ : XV₂ ⟶ V₂)
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map q₁)]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map q₁)]
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map q₂)]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map q₂)]
    (k : V₂ ⟶ V₁) (κ κ' : XV₂ ⟶ XV₁) (sq : κ ≫ q₁ = q₂ ≫ k) (sq' : κ' ≫ q₁ = q₂ ≫ k)
    (h : κ = κ') :
    chartNormMap B S hS q₁ q₂ k κ sq = chartNormMap B S hS q₁ q₂ k κ' sq' := by
  subst h; rfl

/-- The morphism $N_2 \to N_1$ of the normalizations of $W_i$ in $W_i \times_Y X$, induced by a
morphism $k \colon W_2 \to W_1$ over $Y$. -/
def normChartMap {w₁ : yoneda.obj W₁ ⟶ Y} {w₂ : yoneda.obj W₂ ⟶ Y}
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w₁))]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w₁))]
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w₂))]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w₂))]
    (k : W₂ ⟶ W₁) (hk : yoneda.map k ≫ w₁ = w₂) :
    chartNorm B S hS (hrep.snd w₂) ⟶ chartNorm B S hS (hrep.snd w₁) :=
  chartNormMap B S hS (hrep.snd w₁) (hrep.snd w₂) k (chartMap B S hS hrep k hk)
    (chartMap_comp_snd B S hS hrep k hk)

section

variable {w₁ : yoneda.obj W₁ ⟶ Y} {w₂ : yoneda.obj W₂ ⟶ Y} {w₃ : yoneda.obj W₃ ⟶ Y}
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w₁))]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w₁))]
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w₂))]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w₂))]

/-- The induced morphism of the normalizations commutes with the morphisms from the base changes of
$X$. -/
@[reassoc]
lemma chartNormUnit_comp_normChartMap (k : W₂ ⟶ W₁) (hk : yoneda.map k ≫ w₁ = w₂) :
    chartNormUnit B S hS (hrep.snd w₂) ≫ normChartMap B S hS hrep k hk =
      chartMap B S hS hrep k hk ≫ chartNormUnit B S hS (hrep.snd w₁) :=
  chartNormUnit_comp_chartNormMap B S hS _ _ _ _ _

/-- The induced morphism of the normalizations lies over $k$. -/
@[reassoc]
lemma normChartMap_comp_chartNormProj (k : W₂ ⟶ W₁) (hk : yoneda.map k ≫ w₁ = w₂) :
    normChartMap B S hS hrep k hk ≫ chartNormProj B S hS (hrep.snd w₁) =
      chartNormProj B S hS (hrep.snd w₂) ≫ k :=
  chartNormMap_comp_chartNormProj B S hS _ _ _ _ _

/-- The identity induces the identity of the normalization. -/
lemma normChartMap_id :
    normChartMap B S hS hrep (𝟙 W₁) (by simp : yoneda.map (𝟙 W₁) ≫ w₁ = w₁) =
      𝟙 (chartNorm B S hS (hrep.snd w₁)) := by
  refine chartNorm_hom_ext B S hS (hrep.snd w₁) (hrep.snd w₁) (𝟙 W₁) (𝟙 _) (by simp) _ _ ?_ ?_
    (by simp) (by simp)
  · rw [chartNormUnit_comp_normChartMap, chartMap_id]
  · rw [normChartMap_comp_chartNormProj]

/-- The induced morphisms of the normalizations are compatible with composition. -/
lemma normChartMap_comp
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w₃))]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w₃))]
    (k : W₂ ⟶ W₁) (hk : yoneda.map k ≫ w₁ = w₂)
    (k' : W₃ ⟶ W₂) (hk' : yoneda.map k' ≫ w₂ = w₃) :
    normChartMap B S hS hrep k' hk' ≫ normChartMap B S hS hrep k hk =
      normChartMap B S hS hrep (k' ≫ k)
        (by rw [Functor.map_comp, Category.assoc, hk, hk']) := by
  rw [normChartMap, normChartMap, normChartMap, chartNormMap_comp]
  exact chartNormMap_congr_hom B S hS (hrep.snd w₁) (hrep.snd w₃) (k' ≫ k) _ _ _ _
    (chartMap_comp B S hS hrep k hk k' hk')

/-- Equal morphisms $k = k'$ induce equal morphisms of the normalizations. -/
lemma normChartMap_congr (k k' : W₂ ⟶ W₁) (hk : yoneda.map k ≫ w₁ = w₂)
    (hk' : yoneda.map k' ≫ w₁ = w₂) (h : k = k') :
    normChartMap B S hS hrep k hk = normChartMap B S hS hrep k' hk' := by
  subst h; rfl

/-- For $k$ étale, the square of $N_2 \to N_1$ over $k$ is cartesian, as a square of schemes. -/
lemma isPullback_toScheme_map_normChartMap (k : W₂ ⟶ W₁) (hk : yoneda.map k ≫ w₁ = w₂)
    [Etale ((BigFppfOver.toScheme B S hS).map k)] :
    IsPullback ((BigFppfOver.toScheme B S hS).map (normChartMap B S hS hrep k hk))
      ((BigFppfOver.toScheme B S hS).map (chartNormProj B S hS (hrep.snd w₂)))
      ((BigFppfOver.toScheme B S hS).map (chartNormProj B S hS (hrep.snd w₁)))
      ((BigFppfOver.toScheme B S hS).map k) := by
  have _ : Smooth ((BigFppfOver.toScheme B S hS).map k) := inferInstance
  have _ : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    preservesLimitsOfShape_walkingCospan_toScheme B S hS
  exact isPullback_toScheme_map_chartNormMap_of_smooth B S hS (hrep.snd w₁) (hrep.snd w₂) k
    (chartMap B S hS hrep k hk) (chartMap_comp_snd B S hS hrep k hk)
    ((isPullback_chartMap B S hS hrep k hk).map (BigFppfOver.toScheme B S hS))

/-- For $k$ étale, the square of $N_2 \to N_1$ over $k$ is cartesian, as a square of the site. -/
lemma isPullback_normChartMap (k : W₂ ⟶ W₁) (hk : yoneda.map k ≫ w₁ = w₂)
    [Etale ((BigFppfOver.toScheme B S hS).map k)] :
    IsPullback (normChartMap B S hS hrep k hk) (chartNormProj B S hS (hrep.snd w₂))
      (chartNormProj B S hS (hrep.snd w₁)) k := by
  have _ : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    preservesLimitsOfShape_walkingCospan_toScheme B S hS
  have _ : ReflectsLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  exact IsPullback.of_map_of_faithful (BigFppfOver.toScheme B S hS)
    (isPullback_toScheme_map_normChartMap B S hS hrep k hk)

/-- For $k$ étale, the induced morphism of the normalizations is étale. -/
lemma etale_toScheme_map_normChartMap (k : W₂ ⟶ W₁) (hk : yoneda.map k ≫ w₁ = w₂)
    [Etale ((BigFppfOver.toScheme B S hS).map k)] :
    Etale ((BigFppfOver.toScheme B S hS).map (normChartMap B S hS hrep k hk)) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Etale.{u})
    (isPullback_toScheme_map_normChartMap B S hS hrep k hk).flip inferInstance

end

end AlgebraicGeometry.Space.NormalizationGluing
