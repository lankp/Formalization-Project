/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/RelativePicardFunctor.lean
StacksFrontier/AlgebraicGeometry/PicardScheme/BaseChangePullback.lean
StacksFrontier/AlgebraicGeometry/PicardScheme/PicardSequenceSplitExact/SplittingExactness.lean
StacksFrontier/AlgebraicGeometry/PicardScheme/PicardSequenceSplitExact/Surjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; names, texts,
proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Basic

/-!
# Base changes of a morphism to test schemes

Let $f \colon X \to S$ be a morphism of a big fppf site and $X_T = X \times_S T$ for the test
schemes $T$. The functor $T \mapsto X_T$ preserves fibre products, and a section of $f$ induces
sections of all $X_T \to T$.

## Main definitions

* `DCAG.PicardFunctor.baseChangeFunctor`: the functor $T \mapsto X_T$.
* `DCAG.PicardFunctor.baseChangeSection`: the section of $X_T \to T$ induced by a section of $f$.
* `DCAG.PicardFunctor.bigFppfOverChosenPullback`: the fibre product of test schemes.

## Main results

* `DCAG.PicardFunctor.baseChangeMap_isPullback_proj`: $X_U = X_T \times_T U$.
* `DCAG.PicardFunctor.baseChangeMap_isPullback`: $X_{U \times_T V} = X_U \times_{X_T} X_V$.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Limits

/-- **Base change preserves pullback squares**: if `W'`, `U'` and `V'` are the base changes of `W`,
`U` and `V` along a morphism `T' ⟶ T` and `W = U ×_T V`, then `W' = U' ×_{T'} V'`. -/
theorem isPullback_of_isPullback_vert {C : Type*} [Category C] {W U V T W' U' V' T' : C}
    {pw : W' ⟶ W} {pu : U' ⟶ U} {pv : V' ⟶ V} {pt : T' ⟶ T}
    {p : W ⟶ U} {q : W ⟶ V} {a : U ⟶ T} {b : V ⟶ T}
    {p' : W' ⟶ U'} {q' : W' ⟶ V'} {a' : U' ⟶ T'} {b' : V' ⟶ T'}
    (hp : IsPullback p' pw pu p) (hq : IsPullback q' pw pv q)
    (ha : IsPullback a' pu pt a) (hb : IsPullback b' pv pt b)
    (h : IsPullback p q a b) (hcomm : p' ≫ a' = q' ≫ b') :
    IsPullback p' q' a' b' := by
  refine IsPullback.of_bot ?_ hcomm hb
  rw [hq.w, ha.w]
  exact hp.paste_vert h

end DCAG.Limits

namespace DCAG.PicardFunctor

variable (B : BigFppfSite.{u}) {X S : Scheme.{u}} (hX : B.Contains X) (hS : B.Contains S)
  (f : B.obj hX ⟶ B.obj hS)

/-! ### Fibre products -/

/-- The functor `T ↦ X_T`. -/
def baseChangeFunctor : BigFppfOver B S hS ⥤ Scheme.{u} where
  obj T := baseChange B hX hS f T
  map g := baseChangeMap B hX hS f g
  map_id T := baseChangeMap_id B hX hS f T
  map_comp g h := baseChangeMap_comp B hX hS f g h

/-- The first projection of `X_U` is that of `X_T` after `X_U ⟶ X_T`. -/
theorem baseChangeMap_comp_fst {T U : BigFppfOver B S hS} (g : T ⟶ U) :
    baseChangeMap B hX hS f g ≫ pullback.fst (B.inclusion.map f) (B.inclusion.map U.hom) =
      pullback.fst (B.inclusion.map f) (B.inclusion.map T.hom) := by
  simp only [baseChangeMap, pullback.map, pullback.lift_fst, Category.comp_id]

/-- For a morphism `U ⟶ T` of test schemes `X_U = X_T ×_T U`. -/
theorem baseChangeMap_isPullback_proj {U T : BigFppfOver B S hS} (a : U ⟶ T) :
    IsPullback (baseChangeMap B hX hS f a) (baseChangeProj B hX hS f U)
      (baseChangeProj B hX hS f T) (B.inclusion.map a.left) := by
  have hbot : B.inclusion.map a.left ≫ B.inclusion.map T.hom = B.inclusion.map U.hom := by
    rw [← B.inclusion.map_comp, Over.w a]
  have hsnd : baseChangeMap B hX hS f a ≫ baseChangeProj B hX hS f T =
      baseChangeProj B hX hS f U ≫ B.inclusion.map a.left :=
    pullback.lift_snd _ _ _
  refine IsPullback.of_right ?_ hsnd (IsPullback.of_hasPullback _ _)
  rw [baseChangeMap_comp_fst, hbot]
  exact IsPullback.of_hasPullback _ _

/-- **The base change preserves fibre products**: `X_{U ×_T V} = X_U ×_{X_T} X_V`. -/
theorem baseChangeMap_isPullback {W U V T : BigFppfOver B S hS} (p : W ⟶ U) (q : W ⟶ V)
    (a : U ⟶ T) (b : V ⟶ T)
    (h : IsPullback (B.inclusion.map p.left) (B.inclusion.map q.left)
      (B.inclusion.map a.left) (B.inclusion.map b.left))
    (hw : p ≫ a = q ≫ b) :
    IsPullback (baseChangeMap B hX hS f p) (baseChangeMap B hX hS f q)
      (baseChangeMap B hX hS f a) (baseChangeMap B hX hS f b) := by
  refine DCAG.Limits.isPullback_of_isPullback_vert (baseChangeMap_isPullback_proj B hX hS f p)
    (baseChangeMap_isPullback_proj B hX hS f q) (baseChangeMap_isPullback_proj B hX hS f a)
    (baseChangeMap_isPullback_proj B hX hS f b) h ?_
  rw [← baseChangeMap_comp, ← baseChangeMap_comp, hw]

/-- The fibre product of two morphisms of the site. -/
def bigFppfSiteChosenPullback {U V T : B.Schemes} (a : U ⟶ T) (b : V ⟶ T) :
    ChosenPullback a b :=
  let W := B.obj (Scheme.size_pullback_lt a.hom b.hom U.property V.property)
  let p : W ⟶ U := ObjectProperty.homMk (pullback.fst a.hom b.hom)
  let q : W ⟶ V := ObjectProperty.homMk (pullback.snd a.hom b.hom)
  have h : p ≫ a = q ≫ b := ObjectProperty.hom_ext _ pullback.condition
  have hpq : IsPullback (B.inclusion.map p) (B.inclusion.map q) (B.inclusion.map a)
      (B.inclusion.map b) := IsPullback.of_hasPullback a.hom b.hom
  { pullback := W
    p₁ := p
    p₂ := q
    condition := h
    isLimit := (IsPullback.of_map B.inclusion h hpq).isLimit }

/-- The fibre product of two morphisms of test schemes. -/
def bigFppfOverChosenPullback {U V T : BigFppfOver B S hS} (a : U ⟶ T) (b : V ⟶ T) :
    ChosenPullback a b :=
  let c := bigFppfSiteChosenPullback B a.left b.left
  let p : Over.mk (c.p₁ ≫ U.hom) ⟶ U := Over.homMk c.p₁
  let q : Over.mk (c.p₁ ≫ U.hom) ⟶ V := Over.homMk c.p₂ (by
    change c.p₂ ≫ V.hom = c.p₁ ≫ U.hom
    rw [← Over.w a, ← Over.w b, ← Category.assoc, ← Category.assoc, c.condition])
  have h : p ≫ a = q ≫ b := Over.OverMorphism.ext c.condition
  { pullback := Over.mk (c.p₁ ≫ U.hom)
    p₁ := p
    p₂ := q
    condition := h
    isLimit := (IsPullback.of_map (Over.forget (B.obj hS)) h c.isPullback).isLimit }

/-- The base change of the fibre product of two morphisms of test schemes is the fibre product of
the base changes. -/
theorem isPullback_baseChangeMap_bigFppfOverChosenPullback {U V T : BigFppfOver B S hS} (a : U ⟶ T)
    (b : V ⟶ T) :
    IsPullback (baseChangeMap B hX hS f (bigFppfOverChosenPullback B hS a b).p₁)
      (baseChangeMap B hX hS f (bigFppfOverChosenPullback B hS a b).p₂)
      (baseChangeMap B hX hS f a) (baseChangeMap B hX hS f b) :=
  baseChangeMap_isPullback B hX hS f _ _ a b
    (IsPullback.of_hasPullback (B.inclusion.map a.left) (B.inclusion.map b.left))
    (bigFppfOverChosenPullback B hS a b).condition

/-! ### Sections -/

/-- The section of `X_T ⟶ T` induced by a section of `X ⟶ S`. -/
def baseChangeSection (σ : S ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 S)
    (T : BigFppfOver B S hS) :
    (BigFppfOver.toScheme B S hS).obj T ⟶ baseChange B hX hS f T :=
  pullback.lift (B.inclusion.map T.hom ≫ σ) (𝟙 _)
    (by
      change (T.hom.hom ≫ σ) ≫ f.hom = T.hom.hom
      rw [Category.assoc, show σ ≫ f.hom = 𝟙 S from hσ]
      exact Category.comp_id _)

/-- `baseChangeSection` is a section of `X_T ⟶ T`. -/
@[simp]
theorem baseChangeSection_comp_snd (σ : S ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 S)
    (T : BigFppfOver B S hS) :
    baseChangeSection B hX hS f σ hσ T ≫
        pullback.snd (B.inclusion.map f) (B.inclusion.map T.hom) =
      𝟙 _ :=
  pullback.lift_snd _ _ _

variable (σ : S ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 S)

/-- The induced section followed by the projection `X_T ⟶ X` is `T ⟶ S ⟶ X`. -/
@[simp]
theorem baseChangeSection_comp_fst (T : BigFppfOver B S hS) :
    baseChangeSection B hX hS f σ hσ T ≫
        pullback.fst (B.inclusion.map f) (B.inclusion.map T.hom) =
      B.inclusion.map T.hom ≫ σ :=
  pullback.lift_fst _ _ _

/-- The induced sections are compatible with the morphisms `X_T ⟶ X_U`. -/
theorem baseChangeSection_comp_baseChangeMap {T U : BigFppfOver B S hS} (g : T ⟶ U) :
    baseChangeSection B hX hS f σ hσ T ≫ baseChangeMap B hX hS f g =
      B.inclusion.map g.left ≫ baseChangeSection B hX hS f σ hσ U := by
  have hg : B.inclusion.map g.left ≫ B.inclusion.map U.hom = B.inclusion.map T.hom := by
    rw [← Functor.map_comp, Over.w g]
  have hsnd : baseChangeMap B hX hS f g ≫
      pullback.snd (B.inclusion.map f) (B.inclusion.map U.hom) =
        pullback.snd (B.inclusion.map f) (B.inclusion.map T.hom) ≫ B.inclusion.map g.left :=
    pullback.lift_snd _ _ _
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, baseChangeMap_comp_fst, baseChangeSection_comp_fst, Category.assoc,
      baseChangeSection_comp_fst, ← Category.assoc, hg]
  · rw [Category.assoc, hsnd, ← Category.assoc,
      baseChangeSection_comp_snd B hX hS f σ hσ T,
      Category.id_comp, Category.assoc,
      baseChangeSection_comp_snd B hX hS f σ hσ U]
    exact (Category.comp_id _).symm

include hσ in
/-- The sections of the `X_T ⟶ T` induced by a section of `f` are natural in `T`. -/
def baseChangeSectionNatTrans :
    BigFppfOver.toScheme B S hS ⟶ baseChangeFunctor B hX hS f where
  app T := baseChangeSection B hX hS f σ hσ T
  naturality _ _ g := (baseChangeSection_comp_baseChangeMap B hX hS f σ hσ g).symm

end DCAG.PicardFunctor

end
