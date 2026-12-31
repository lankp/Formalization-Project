/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NormalizationAtlasRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Quotients.AlgebraicQuotient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NormalizationBaseChange

/-!
# The normalizations of the charts are an étale equivalence relation

Let `f : X ⟶ Y` be a representable morphism, `w : h_U ⟶ Y` a chart and `R = U ×[Y] U` with
projections `pr₁, pr₂`.  Let `N(U)` and `N(R)` be the normalizations of `U` and `R` in the charts of
`f` (`Space.chartNorm`).  If `w` is étale, then the induced morphisms `N(R) ⇉ N(U)` are an étale
equivalence relation over `S`.

## Main definitions

* `Space.NormalizationGluing.relDiag`, `Space.NormalizationGluing.relSwap`,
  `Space.NormalizationGluing.rel₂Outer`: the diagonal, the swap and the composition of `R`.
* `Space.NormalizationGluing.normRelFst`, `Space.NormalizationGluing.normRelSnd`: the morphisms
  `N(R) ⇉ N(U)`.

## Main results

* `Space.NormalizationGluing.isPullback_normRel₂`: `N(R ×[U] R)` is the fibre product of `N(R)` and
  `N(R)` over `N(U)`.
* `Space.NormalizationGluing.isEtaleEquivalenceRelation_normRel`

## References

* [Stacks Project, Tag 02WS](https://stacks.math.columbia.edu/tag/02WS)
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
  {U R : BigFppfOver B S hS} (w : yoneda.obj U ⟶ Y) (pr₁ pr₂ : R ⟶ U)

/-- The morphism `h_R ⟶ Y`. -/
def relBase : yoneda.obj R ⟶ Y := yoneda.map pr₁ ≫ w

/-- The morphism `h_(R ×[U] R) ⟶ Y`. -/
def rel₂Base : yoneda.obj (Limits.pullback pr₂ pr₁) ⟶ Y :=
  yoneda.map (Limits.pullback.fst pr₂ pr₁) ≫ relBase B S hS w pr₁

variable (hsq : IsPullback (yoneda.map pr₁) (yoneda.map pr₂) w w)

/-- The first projection of `R` is a morphism over `Y`. -/
lemma yoneda_map_pr₁_comp : yoneda.map pr₁ ≫ w = relBase B S hS w pr₁ := rfl

include hsq in
/-- The second projection of `R` is a morphism over `Y`. -/
lemma yoneda_map_pr₂_comp : yoneda.map pr₂ ≫ w = relBase B S hS w pr₁ := hsq.w.symm

/-- The diagonal `U ⟶ R`. -/
def relDiag : U ⟶ R :=
  yoneda.preimage (hsq.lift (𝟙 (yoneda.obj U)) (𝟙 (yoneda.obj U)) rfl)

/-- The first component of the diagonal is the identity. -/
@[reassoc]
lemma relDiag_comp_pr₁ : relDiag B S hS w pr₁ pr₂ hsq ≫ pr₁ = 𝟙 U :=
  yoneda.map_injective (by simp [relDiag])

/-- The second component of the diagonal is the identity. -/
@[reassoc]
lemma relDiag_comp_pr₂ : relDiag B S hS w pr₁ pr₂ hsq ≫ pr₂ = 𝟙 U :=
  yoneda.map_injective (by simp [relDiag])

/-- The swap `R ⟶ R`. -/
def relSwap : R ⟶ R :=
  yoneda.preimage (hsq.lift (yoneda.map pr₂) (yoneda.map pr₁) hsq.w.symm)

/-- The first component of the swap is `pr₂`. -/
@[reassoc]
lemma relSwap_comp_pr₁ : relSwap B S hS w pr₁ pr₂ hsq ≫ pr₁ = pr₂ :=
  yoneda.map_injective (by simp [relSwap])

/-- The second component of the swap is `pr₁`. -/
@[reassoc]
lemma relSwap_comp_pr₂ : relSwap B S hS w pr₁ pr₂ hsq ≫ pr₂ = pr₁ :=
  yoneda.map_injective (by simp [relSwap])

include hsq in
/-- The first and the last point of `R ×[U] R` agree in `Y`. -/
lemma rel₂_middle_comp :
    yoneda.map (Limits.pullback.fst pr₂ pr₁ ≫ pr₁) ≫ w =
      yoneda.map (Limits.pullback.snd pr₂ pr₁ ≫ pr₂) ≫ w := by
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hsq.w,
    ← hsq.w, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← Limits.pullback.condition, Functor.map_comp, Category.assoc, hsq.w, ← Category.assoc,
    ← Functor.map_comp]

/-- The composition `R ×[U] R ⟶ R`: the first and the last point. -/
def rel₂Outer : Limits.pullback pr₂ pr₁ ⟶ R :=
  yoneda.preimage (hsq.lift (yoneda.map (Limits.pullback.fst pr₂ pr₁ ≫ pr₁))
    (yoneda.map (Limits.pullback.snd pr₂ pr₁ ≫ pr₂)) (rel₂_middle_comp B S hS w pr₁ pr₂ hsq))

/-- The first component of the composition. -/
@[reassoc]
lemma rel₂Outer_comp_pr₁ :
    rel₂Outer B S hS w pr₁ pr₂ hsq ≫ pr₁ = Limits.pullback.fst pr₂ pr₁ ≫ pr₁ :=
  yoneda.map_injective (by simp [rel₂Outer])

/-- The second component of the composition. -/
@[reassoc]
lemma rel₂Outer_comp_pr₂ :
    rel₂Outer B S hS w pr₁ pr₂ hsq ≫ pr₂ = Limits.pullback.snd pr₂ pr₁ ≫ pr₂ :=
  yoneda.map_injective (by simp [rel₂Outer])

/-- The diagonal is a morphism over `Y`. -/
lemma yoneda_map_relDiag_comp :
    yoneda.map (relDiag B S hS w pr₁ pr₂ hsq) ≫ relBase B S hS w pr₁ = w := by
  rw [relBase, ← Category.assoc, ← Functor.map_comp, relDiag_comp_pr₁,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The swap is a morphism over `Y`. -/
lemma yoneda_map_relSwap_comp :
    yoneda.map (relSwap B S hS w pr₁ pr₂ hsq) ≫ relBase B S hS w pr₁ =
      relBase B S hS w pr₁ := by
  rw [relBase, ← Category.assoc, ← Functor.map_comp, relSwap_comp_pr₁]
  exact yoneda_map_pr₂_comp B S hS w pr₁ pr₂ hsq

/-- The first projection of `R ×[U] R` is a morphism over `Y`. -/
lemma yoneda_map_rel₂Fst_comp :
    yoneda.map (Limits.pullback.fst pr₂ pr₁) ≫ relBase B S hS w pr₁ =
      rel₂Base B S hS w pr₁ pr₂ := rfl

include hsq in
/-- The second projection of `R ×[U] R` is a morphism over `Y`. -/
lemma yoneda_map_rel₂Snd_comp :
    yoneda.map (Limits.pullback.snd pr₂ pr₁) ≫ relBase B S hS w pr₁ =
      rel₂Base B S hS w pr₁ pr₂ := by
  calc yoneda.map (Limits.pullback.snd pr₂ pr₁) ≫ relBase B S hS w pr₁
      = yoneda.map (Limits.pullback.snd pr₂ pr₁ ≫ pr₁) ≫ w := by
        rw [relBase, ← Category.assoc, ← Functor.map_comp]
    _ = yoneda.map (Limits.pullback.fst pr₂ pr₁ ≫ pr₂) ≫ w := by rw [Limits.pullback.condition]
    _ = yoneda.map (Limits.pullback.fst pr₂ pr₁) ≫ yoneda.map pr₂ ≫ w := by
        rw [Functor.map_comp, Category.assoc]
    _ = rel₂Base B S hS w pr₁ pr₂ := by
        rw [yoneda_map_pr₂_comp B S hS w pr₁ pr₂ hsq, rel₂Base]

/-- The composition is a morphism over `Y`. -/
lemma yoneda_map_rel₂Outer_comp :
    yoneda.map (rel₂Outer B S hS w pr₁ pr₂ hsq) ≫ relBase B S hS w pr₁ =
      rel₂Base B S hS w pr₁ pr₂ := by
  rw [rel₂Base, relBase, ← Category.assoc, ← Functor.map_comp,
    rel₂Outer_comp_pr₁, Functor.map_comp, Category.assoc]

variable [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w))]
  [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd (relBase B S hS w pr₁)))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd (relBase B S hS w pr₁)))]
  [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))]

/-- The morphism `N(R) ⟶ N(U)` over `pr₁`. -/
def normRelFst : chartNorm B S hS (hrep.snd (relBase B S hS w pr₁)) ⟶
    chartNorm B S hS (hrep.snd w) :=
  normChartMap B S hS hrep pr₁ (yoneda_map_pr₁_comp B S hS w pr₁)

/-- The morphism `N(R) ⟶ N(U)` over `pr₂`. -/
def normRelSnd : chartNorm B S hS (hrep.snd (relBase B S hS w pr₁)) ⟶
    chartNorm B S hS (hrep.snd w) :=
  normChartMap B S hS hrep pr₂ (yoneda_map_pr₂_comp B S hS w pr₁ pr₂ hsq)

/-- The morphism `N(U) ⟶ N(R)` over the diagonal. -/
def normRelDiag : chartNorm B S hS (hrep.snd w) ⟶
    chartNorm B S hS (hrep.snd (relBase B S hS w pr₁)) :=
  normChartMap B S hS hrep (relDiag B S hS w pr₁ pr₂ hsq)
    (yoneda_map_relDiag_comp B S hS w pr₁ pr₂ hsq)

/-- The morphism `N(R) ⟶ N(R)` over the swap. -/
def normRelSwap : chartNorm B S hS (hrep.snd (relBase B S hS w pr₁)) ⟶
    chartNorm B S hS (hrep.snd (relBase B S hS w pr₁)) :=
  normChartMap B S hS hrep (relSwap B S hS w pr₁ pr₂ hsq)
    (yoneda_map_relSwap_comp B S hS w pr₁ pr₂ hsq)

/-- The morphism `N(R ×[U] R) ⟶ N(R)` over the first projection. -/
def normRel₂Fst : chartNorm B S hS (hrep.snd (rel₂Base B S hS w pr₁ pr₂)) ⟶
    chartNorm B S hS (hrep.snd (relBase B S hS w pr₁)) :=
  normChartMap B S hS hrep (Limits.pullback.fst pr₂ pr₁)
    (yoneda_map_rel₂Fst_comp B S hS w pr₁ pr₂)

/-- The morphism `N(R ×[U] R) ⟶ N(R)` over the second projection. -/
def normRel₂Snd : chartNorm B S hS (hrep.snd (rel₂Base B S hS w pr₁ pr₂)) ⟶
    chartNorm B S hS (hrep.snd (relBase B S hS w pr₁)) :=
  normChartMap B S hS hrep (Limits.pullback.snd pr₂ pr₁)
    (yoneda_map_rel₂Snd_comp B S hS w pr₁ pr₂ hsq)

/-- The morphism `N(R ×[U] R) ⟶ N(R)` over the composition. -/
def normRel₂Outer : chartNorm B S hS (hrep.snd (rel₂Base B S hS w pr₁ pr₂)) ⟶
    chartNorm B S hS (hrep.snd (relBase B S hS w pr₁)) :=
  normChartMap B S hS hrep (rel₂Outer B S hS w pr₁ pr₂ hsq)
    (yoneda_map_rel₂Outer_comp B S hS w pr₁ pr₂ hsq)

/-- A composite of morphisms of chart normalizations is the one over the composite. -/
private lemma normChartMap_comp_eq {W₁ W₂ W₃ : BigFppfOver B S hS}
    {w₁ : yoneda.obj W₁ ⟶ Y} {w₂ : yoneda.obj W₂ ⟶ Y} {w₃ : yoneda.obj W₃ ⟶ Y}
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w₁))]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w₁))]
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w₂))]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w₂))]
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w₃))]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w₃))]
    (k : W₂ ⟶ W₁) (hk : yoneda.map k ≫ w₁ = w₂) (k' : W₃ ⟶ W₂) (hk' : yoneda.map k' ≫ w₂ = w₃)
    (m : W₃ ⟶ W₁) (hm : yoneda.map m ≫ w₁ = w₃) (h : k' ≫ k = m) :
    normChartMap B S hS hrep k' hk' ≫ normChartMap B S hS hrep k hk =
      normChartMap B S hS hrep m hm :=
  (normChartMap_comp B S hS hrep k hk k' hk').trans (normChartMap_congr B S hS hrep _ _ _ _ h)

omit [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))] in
/-- Reflexivity, for the first morphism. -/
lemma normRelDiag_comp_normRelFst :
    normRelDiag B S hS hrep w pr₁ pr₂ hsq ≫ normRelFst B S hS hrep w pr₁ =
      𝟙 (chartNorm B S hS (hrep.snd w)) :=
  (normChartMap_comp_eq B S hS hrep _ _ _ _ _ (by simp)
    (relDiag_comp_pr₁ B S hS w pr₁ pr₂ hsq)).trans (normChartMap_id B S hS hrep)

omit [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))] in
/-- Reflexivity, for the second morphism. -/
lemma normRelDiag_comp_normRelSnd :
    normRelDiag B S hS hrep w pr₁ pr₂ hsq ≫ normRelSnd B S hS hrep w pr₁ pr₂ hsq =
      𝟙 (chartNorm B S hS (hrep.snd w)) :=
  (normChartMap_comp_eq B S hS hrep _ _ _ _ _ (by simp)
    (relDiag_comp_pr₂ B S hS w pr₁ pr₂ hsq)).trans (normChartMap_id B S hS hrep)

omit [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))] in
/-- Symmetry, for the first morphism. -/
lemma normRelSwap_comp_normRelFst :
    normRelSwap B S hS hrep w pr₁ pr₂ hsq ≫ normRelFst B S hS hrep w pr₁ =
      normRelSnd B S hS hrep w pr₁ pr₂ hsq :=
  normChartMap_comp_eq B S hS hrep _ _ _ _ _ _ (relSwap_comp_pr₁ B S hS w pr₁ pr₂ hsq)

omit [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))] in
/-- Symmetry, for the second morphism. -/
lemma normRelSwap_comp_normRelSnd :
    normRelSwap B S hS hrep w pr₁ pr₂ hsq ≫ normRelSnd B S hS hrep w pr₁ pr₂ hsq =
      normRelFst B S hS hrep w pr₁ :=
  normChartMap_comp_eq B S hS hrep _ _ _ _ _ _ (relSwap_comp_pr₂ B S hS w pr₁ pr₂ hsq)

/-- The two morphisms `N(R ×[U] R) ⟶ N(R)` agree at the middle point. -/
lemma normRel₂Snd_comp_normRelFst :
    normRel₂Snd B S hS hrep w pr₁ pr₂ hsq ≫ normRelFst B S hS hrep w pr₁ =
      normRel₂Fst B S hS hrep w pr₁ pr₂ ≫ normRelSnd B S hS hrep w pr₁ pr₂ hsq := by
  rw [normRel₂Snd, normRelFst, normChartMap_comp, normRel₂Fst, normRelSnd, normChartMap_comp]
  exact normChartMap_congr B S hS hrep _ _ _ _ Limits.pullback.condition.symm

/-- Transitivity, for the second morphism. -/
lemma normRel₂Outer_comp_normRelSnd :
    normRel₂Outer B S hS hrep w pr₁ pr₂ hsq ≫ normRelSnd B S hS hrep w pr₁ pr₂ hsq =
      normRel₂Snd B S hS hrep w pr₁ pr₂ hsq ≫ normRelSnd B S hS hrep w pr₁ pr₂ hsq := by
  rw [normRel₂Outer, normRelSnd, normChartMap_comp, normRel₂Snd, normChartMap_comp]
  exact normChartMap_congr B S hS hrep _ _ _ _ (rel₂Outer_comp_pr₂ B S hS w pr₁ pr₂ hsq)

/-- Transitivity, for the first morphism. -/
lemma normRel₂Outer_comp_normRelFst :
    normRel₂Outer B S hS hrep w pr₁ pr₂ hsq ≫ normRelFst B S hS hrep w pr₁ =
      normRel₂Fst B S hS hrep w pr₁ pr₂ ≫ normRelFst B S hS hrep w pr₁ := by
  rw [normRel₂Outer, normRelFst, normChartMap_comp, normRel₂Fst, normChartMap_comp]
  exact normChartMap_congr B S hS hrep _ _ _ _ (rel₂Outer_comp_pr₁ B S hS w pr₁ pr₂ hsq)

variable (hwet : (MorphismProperty.inverseImage
  (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
  (BigFppfOver.toScheme B S hS)).presheaf w)

/-- A base change in the site of an étale morphism is étale. -/
private lemma etale_toScheme_map_of_isPullback {A C D E : BigFppfOver B S hS} {a : E ⟶ C}
    {b : E ⟶ A} {c : C ⟶ D} {d : A ⟶ D} (sq : IsPullback a b c d)
    (h : Etale ((BigFppfOver.toScheme B S hS).map c)) :
    Etale ((BigFppfOver.toScheme B S hS).map b) :=
  have _ := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @AlgebraicGeometry.Etale.{u})
    (sq.map (BigFppfOver.toScheme B S hS)) h

include hsq hwet in
/-- If `w` is étale, then so is `pr₂`. -/
lemma etale_toScheme_map_pr₂ : Etale ((BigFppfOver.toScheme B S hS).map pr₂) :=
  hwet.property w (yoneda.map pr₁) pr₂ hsq

include hsq hwet in
/-- If `w` is étale, then so is `pr₁`. -/
lemma etale_toScheme_map_pr₁ : Etale ((BigFppfOver.toScheme B S hS).map pr₁) :=
  hwet.property w (yoneda.map pr₂) pr₁ hsq.flip

include hsq hwet in
/-- If `w` is étale, then so is the first projection of `R ×[U] R`. -/
lemma etale_toScheme_map_rel₂Fst :
    Etale ((BigFppfOver.toScheme B S hS).map (Limits.pullback.fst pr₂ pr₁)) :=
  etale_toScheme_map_of_isPullback B S hS (IsPullback.of_hasPullback pr₂ pr₁).flip
    (etale_toScheme_map_pr₁ B S hS w pr₁ pr₂ hsq hwet)

include hsq hwet in
/-- If `w` is étale, then so is the second projection of `R ×[U] R`. -/
lemma etale_toScheme_map_rel₂Snd :
    Etale ((BigFppfOver.toScheme B S hS).map (Limits.pullback.snd pr₂ pr₁)) :=
  etale_toScheme_map_of_isPullback B S hS (IsPullback.of_hasPullback pr₂ pr₁)
    (etale_toScheme_map_pr₂ B S hS w pr₁ pr₂ hsq hwet)

include hsq hwet in
omit [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))] in
/-- `N(R)` is the base change of `N(U)` along `pr₁`. -/
lemma isPullback_normRelFst :
    IsPullback (normRelFst B S hS hrep w pr₁)
      (chartNormProj B S hS (hrep.snd (relBase B S hS w pr₁)))
      (chartNormProj B S hS (hrep.snd w)) pr₁ := by
  have _ : Etale ((BigFppfOver.toScheme B S hS).map pr₁) :=
    etale_toScheme_map_pr₁ B S hS w pr₁ pr₂ hsq hwet
  exact isPullback_normChartMap B S hS hrep pr₁ (yoneda_map_pr₁_comp B S hS w pr₁)

include hsq hwet in
omit [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))] in
/-- `N(R)` is the base change of `N(U)` along `pr₂`. -/
lemma isPullback_normRelSnd :
    IsPullback (normRelSnd B S hS hrep w pr₁ pr₂ hsq)
      (chartNormProj B S hS (hrep.snd (relBase B S hS w pr₁)))
      (chartNormProj B S hS (hrep.snd w)) pr₂ := by
  have _ : Etale ((BigFppfOver.toScheme B S hS).map pr₂) :=
    etale_toScheme_map_pr₂ B S hS w pr₁ pr₂ hsq hwet
  exact isPullback_normChartMap B S hS hrep pr₂ (yoneda_map_pr₂_comp B S hS w pr₁ pr₂ hsq)

include hsq hwet in
omit [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w))] in
/-- `N(R ×[U] R)` is the base change of `N(R)` along the first projection. -/
lemma isPullback_normRel₂Fst :
    IsPullback (normRel₂Fst B S hS hrep w pr₁ pr₂)
      (chartNormProj B S hS (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))
      (chartNormProj B S hS (hrep.snd (relBase B S hS w pr₁))) (Limits.pullback.fst pr₂ pr₁) := by
  have _ : Etale ((BigFppfOver.toScheme B S hS).map (Limits.pullback.fst pr₂ pr₁)) :=
    etale_toScheme_map_rel₂Fst B S hS w pr₁ pr₂ hsq hwet
  exact isPullback_normChartMap B S hS hrep (Limits.pullback.fst pr₂ pr₁)
    (yoneda_map_rel₂Fst_comp B S hS w pr₁ pr₂)

include hsq hwet in
omit [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w))] in
/-- `N(R ×[U] R)` is the base change of `N(R)` along the second projection. -/
lemma isPullback_normRel₂Snd :
    IsPullback (normRel₂Snd B S hS hrep w pr₁ pr₂ hsq)
      (chartNormProj B S hS (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))
      (chartNormProj B S hS (hrep.snd (relBase B S hS w pr₁))) (Limits.pullback.snd pr₂ pr₁) := by
  have _ : Etale ((BigFppfOver.toScheme B S hS).map (Limits.pullback.snd pr₂ pr₁)) :=
    etale_toScheme_map_rel₂Snd B S hS w pr₁ pr₂ hsq hwet
  exact isPullback_normChartMap B S hS hrep (Limits.pullback.snd pr₂ pr₁)
    (yoneda_map_rel₂Snd_comp B S hS w pr₁ pr₂ hsq)

include hsq hwet in
/-- `N(R ×[U] R)` is the fibre product of `N(R)` and `N(R)` over `N(U)`. -/
lemma isPullback_normRel₂ :
    IsPullback (normRel₂Snd B S hS hrep w pr₁ pr₂ hsq) (normRel₂Fst B S hS hrep w pr₁ pr₂)
      (normRelFst B S hS hrep w pr₁) (normRelSnd B S hS hrep w pr₁ pr₂ hsq) := by
  have houter := (isPullback_normRel₂Snd B S hS hrep w pr₁ pr₂ hsq hwet).paste_vert
    (IsPullback.of_hasPullback pr₂ pr₁).flip
  rw [← (isPullback_normRel₂Fst B S hS hrep w pr₁ pr₂ hsq hwet).w,
    ← (isPullback_normRelFst B S hS hrep w pr₁ pr₂ hsq hwet).w] at houter
  exact houter.of_bot (normRel₂Snd_comp_normRelFst B S hS hrep w pr₁ pr₂ hsq)
    (isPullback_normRelSnd B S hS hrep w pr₁ pr₂ hsq hwet)

include hsq hwet in
omit [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))] in
/-- The two morphisms `N(R) ⟶ N(U)` are jointly monic. -/
lemma jointlyMono₂_normRel :
    JointlyMono₂ (yoneda.map (normRelSnd B S hS hrep w pr₁ pr₂ hsq))
      (yoneda.map (normRelFst B S hS hrep w pr₁)) := by
  have hA := (isPullback_normRelFst B S hS hrep w pr₁ pr₂ hsq hwet).map yoneda
  have hB := (isPullback_normRelSnd B S hS hrep w pr₁ pr₂ hsq hwet).map yoneda
  refine ⟨fun Z a b h₁ h₂ ↦ hA.hom_ext h₂ (hsq.hom_ext ?_ ?_)⟩
  · rw [Category.assoc, Category.assoc, ← hA.w, ← Category.assoc, ← Category.assoc, h₂]
  · rw [Category.assoc, Category.assoc, ← hB.w, ← Category.assoc, ← Category.assoc, h₁]

include hsq hwet in
/-- The equivalence relation `N(R) ⇉ N(U)` of presheaves. -/
def normRelEquivalenceRelation :
    EquivalenceRelation (yoneda.map (normRelSnd B S hS hrep w pr₁ pr₂ hsq))
      (yoneda.map (normRelFst B S hS hrep w pr₁)) where
  __ := jointlyMono₂_normRel B S hS hrep w pr₁ pr₂ hsq hwet
  r := yoneda.map (normRelDiag B S hS hrep w pr₁ pr₂ hsq)
  reflexivity₁ := by
    rw [← Functor.map_comp, normRelDiag_comp_normRelSnd, CategoryTheory.Functor.map_id]
  reflexivity₂ := by
    rw [← Functor.map_comp, normRelDiag_comp_normRelFst, CategoryTheory.Functor.map_id]
  s := yoneda.map (normRelSwap B S hS hrep w pr₁ pr₂ hsq)
  symmetry₁ := by rw [← Functor.map_comp, normRelSwap_comp_normRelSnd]
  symmetry₂ := by rw [← Functor.map_comp, normRelSwap_comp_normRelFst]
  c := ((isPullback_normRel₂ B S hS hrep w pr₁ pr₂ hsq hwet).map yoneda).cone
  isLimit := ((isPullback_normRel₂ B S hS hrep w pr₁ pr₂ hsq hwet).map yoneda).isLimit
  t := yoneda.map (normRel₂Outer B S hS hrep w pr₁ pr₂ hsq)
  transitivity₁ := (yoneda.map_comp _ _).symm.trans
    ((congrArg yoneda.map (normRel₂Outer_comp_normRelSnd B S hS hrep w pr₁ pr₂ hsq)).trans
      (yoneda.map_comp _ _))
  transitivity₂ := (yoneda.map_comp _ _).symm.trans
    ((congrArg yoneda.map (normRel₂Outer_comp_normRelFst B S hS hrep w pr₁ pr₂ hsq)).trans
      (yoneda.map_comp _ _))

include hsq hwet in
/-- If `w` is étale, then `N(R) ⇉ N(U)` is an étale equivalence relation over `S`. -/
theorem isEtaleEquivalenceRelation_normRel :
    DCAG.Groupoids.IsEtaleEquivalenceRelation
      (relation B S hS (normRelFst B S hS hrep w pr₁)
        (normRelSnd B S hS hrep w pr₁ pr₂ hsq)) := by
  have _ : Etale ((BigFppfOver.toScheme B S hS).map pr₁) :=
    etale_toScheme_map_pr₁ B S hS w pr₁ pr₂ hsq hwet
  have _ : Etale ((BigFppfOver.toScheme B S hS).map pr₂) :=
    etale_toScheme_map_pr₂ B S hS w pr₁ pr₂ hsq hwet
  refine isEtaleEquivalenceRelation_of_embedding B S hS _ _ yoneda (Iso.refl _) ?_
    (etale_toScheme_map_normChartMap B S hS hrep pr₂ (yoneda_map_pr₂_comp B S hS w pr₁ pr₂ hsq))
    (etale_toScheme_map_normChartMap B S hS hrep pr₁ (yoneda_map_pr₁_comp B S hS w pr₁))
  simp only [Iso.refl_hom, Category.id_comp]
  exact (normRelEquivalenceRelation B S hS hrep w pr₁ pr₂ hsq hwet).isEquivalenceRelation

end AlgebraicGeometry.Space.NormalizationGluing
