/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Scheme/RestrictOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Scheme.SingleMorphism

/-!
# Restriction of a descent datum to an invariant open subset

Let `f : X ⟶ S` be a morphism of schemes and `(V, φ)` a descent datum relative to `f`, with
`φ : V ×[S] X ≃ X ×[S] V`.

## Main definitions

* `AlgebraicGeometry.DescentDatum.IsTransitionInvariant`: an open subset `W` of `V` is invariant if
  `φ` maps `W ×[S] X` onto `X ×[S] W`.
* `AlgebraicGeometry.DescentDatum.restrictOpen`: the restriction of the datum to `W`.

## Main results

* `AlgebraicGeometry.DescentDatum.restrictOpen_transition_hom_left`: the gluing isomorphism of the
  restriction is the restriction of `φ`.

## References

* [Stacks Project, Tag 0AP4](https://stacks.math.columbia.edu/tag/0AP4)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory Limits

namespace DescentDatum

variable {S X : Scheme.{u}} {f : X ⟶ S} (D : DescentDatum f) (W : D.over.left.Opens)

/-! ### The open subscheme as a scheme over `X` -/

/-- An open subset `W` of `V` as a scheme over `X`. -/
abbrev restrictOpenObj : Over X := Over.mk (W.ι ≫ D.over.hom)

/-- The inclusion of `W` in `V` as a morphism over `X`. -/
abbrev restrictOpenι : D.restrictOpenObj W ⟶ D.over := Over.homMk W.ι

/-- The inclusion of `W` in `V` as a morphism over `S`. -/
abbrev restrictOpenιMap :
    (Over.map f).obj (D.restrictOpenObj W) ⟶ (Over.map f).obj D.over :=
  (Over.map f).map (D.restrictOpenι W)

/-- The inclusion of `W` in `V` is a monomorphism over `S`. -/
instance : Mono (D.restrictOpenιMap W) :=
  Over.mono_of_mono_left _ (hk := inferInstanceAs (Mono W.ι))

/-- The inclusion of `W` in `V` is compatible with the morphisms to `X`. -/
@[reassoc (attr := simp)]
lemma restrictOpenιMap_comp_structureMap :
    D.restrictOpenιMap W ≫ structureMap f D.over = structureMap f (D.restrictOpenObj W) := by
  ext
  rfl

/-! ### Invariance of an open under the gluing isomorphism -/

/-- An open subset `W` of the scheme `V` of a descent datum is invariant if the gluing isomorphism
maps `W ×[S] X` onto `X ×[S] W`. -/
def IsTransitionInvariant : Prop :=
  D.transitionPullbackIso.hom ''ᵁ (pullback.fst (D.over.hom ≫ f) f ⁻¹ᵁ W) =
    pullback.snd f (D.over.hom ≫ f) ⁻¹ᵁ W

/-- The equality of open subsets that defines invariance. -/
lemma isTransitionInvariant_def (hW : D.IsTransitionInvariant W) :
    D.transitionPullbackIso.hom ''ᵁ (pullback.fst (D.over.hom ≫ f) f ⁻¹ᵁ W) =
      pullback.snd f (D.over.hom ≫ f) ⁻¹ᵁ W := hW

/-- The gluing isomorphism maps points of `W ×[S] X` to points of `X ×[S] W`, for `W` invariant. -/
lemma mem_of_isTransitionInvariant (hW : D.IsTransitionInvariant W)
    (z : ↥(pullback (D.over.hom ≫ f) f)) (hz : pullback.fst (D.over.hom ≫ f) f z ∈ W) :
    pullback.snd f (D.over.hom ≫ f) (D.transitionPullbackIso.hom z) ∈ W := by
  have h : D.transitionPullbackIso.hom z ∈
      D.transitionPullbackIso.hom ''ᵁ (pullback.fst (D.over.hom ≫ f) f ⁻¹ᵁ W) := ⟨z, hz, rfl⟩
  rwa [D.isTransitionInvariant_def W hW] at h

/-- The inverse of the gluing isomorphism maps points of `X ×[S] W` to points of `W ×[S] X`, for `W`
invariant. -/
lemma mem_of_isTransitionInvariant' (hW : D.IsTransitionInvariant W)
    (z : ↥(pullback f (D.over.hom ≫ f))) (hz : pullback.snd f (D.over.hom ≫ f) z ∈ W) :
    pullback.fst (D.over.hom ≫ f) f (D.transitionPullbackIso.inv z) ∈ W := by
  have h : z ∈ pullback.snd f (D.over.hom ≫ f) ⁻¹ᵁ W := hz
  rw [← D.isTransitionInvariant_def W hW] at h
  obtain ⟨y, hy, rfl⟩ := h
  have e : D.transitionPullbackIso.inv (D.transitionPullbackIso.hom y) = y :=
    (Scheme.homeoOfIso D.transitionPullbackIso).symm_apply_apply y
  have h' : pullback.fst (D.over.hom ≫ f) f
      (D.transitionPullbackIso.inv (D.transitionPullbackIso.hom y)) ∈ W := by
    rwa [e]
  exact h'

/-! ### The two components of the restricted gluing map, before restriction -/

/-- The morphism `W ×[S] X ⟶ V` given by `φ`. -/
abbrev restrictOpenSndAux :
    (Over.map f).obj (D.restrictOpenObj W) ⨯ Over.mk f ⟶ (Over.map f).obj D.over :=
  prod.map (D.restrictOpenιMap W) (𝟙 (Over.mk f)) ≫ D.transition.hom.left ≫ prod.snd

/-- The morphism `X ×[S] W ⟶ V` given by `φ⁻¹`. -/
abbrev restrictOpenFstAux :
    Over.mk f ⨯ (Over.map f).obj (D.restrictOpenObj W) ⟶ (Over.map f).obj D.over :=
  prod.map (𝟙 (Over.mk f)) (D.restrictOpenιMap W) ≫ D.transition.inv.left ≫ prod.fst

/-! ### Transporting between the `Over S`-products and the fibre products -/

/-- The first projection of `V ×[S] X` on the fibre product and on the product over `S`. -/
lemma prodLeftIso_hom_pullbackFst :
    (Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f)).hom ≫
        pullback.fst (D.over.hom ≫ f) f =
      (prod.fst : (Over.map f).obj D.over ⨯ Over.mk f ⟶ (Over.map f).obj D.over).left :=
  Over.prodLeftIsoPullback_hom_fst _ _

/-- The second projection of `X ×[S] V` on the fibre product and on the product over `S`. -/
lemma prodLeftIso_hom_pullbackSnd :
    (Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj D.over)).hom ≫
        pullback.snd f (D.over.hom ≫ f) =
      (prod.snd : Over.mk f ⨯ (Over.map f).obj D.over ⟶ (Over.map f).obj D.over).left :=
  Over.prodLeftIsoPullback_hom_snd _ _

/-- The morphism `W ×[S] X ⟶ V ×[S] X ⟶ V` is the projection to `W`. -/
lemma prodMapιMap_left_comp_pullbackFst :
    (prod.map (D.restrictOpenιMap W) (𝟙 (Over.mk f))).left ≫
        (Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f)).hom ≫
          pullback.fst (D.over.hom ≫ f) f =
      (prod.fst : (Over.map f).obj (D.restrictOpenObj W) ⨯ Over.mk f ⟶
        (Over.map f).obj (D.restrictOpenObj W)).left ≫ W.ι := by
  rw [D.prodLeftIso_hom_pullbackFst]
  exact congrArg Over.Hom.left (prod.map_fst _ _)

/-- The morphism `X ×[S] W ⟶ X ×[S] V ⟶ V` is the projection to `W`. -/
lemma prodMapιMap_left_comp_pullbackSnd :
    (prod.map (𝟙 (Over.mk f)) (D.restrictOpenιMap W)).left ≫
        (Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj D.over)).hom ≫
          pullback.snd f (D.over.hom ≫ f) =
      (prod.snd : Over.mk f ⨯ (Over.map f).obj (D.restrictOpenObj W) ⟶
        (Over.map f).obj (D.restrictOpenObj W)).left ≫ W.ι := by
  rw [D.prodLeftIso_hom_pullbackSnd]
  exact congrArg Over.Hom.left (prod.map_snd _ _)

/-- The morphism `restrictOpenSndAux` on the fibre products. -/
lemma restrictOpenSndAux_left :
    (D.restrictOpenSndAux W).left =
      (prod.map (D.restrictOpenιMap W) (𝟙 (Over.mk f))).left ≫
        (Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f)).hom ≫
          D.transitionPullbackIso.hom ≫ pullback.snd f (D.over.hom ≫ f) := by
  have hΦ : D.transitionPullbackIso.hom =
      (Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f)).inv ≫
        D.transition.hom.left.left ≫
          (Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj D.over)).hom := rfl
  rw [hΦ]
  simp only [restrictOpenSndAux, Over.comp_left, Category.assoc, Iso.hom_inv_id_assoc,
    D.prodLeftIso_hom_pullbackSnd]

/-- The morphism `restrictOpenFstAux` on the fibre products. -/
lemma restrictOpenFstAux_left :
    (D.restrictOpenFstAux W).left =
      (prod.map (𝟙 (Over.mk f)) (D.restrictOpenιMap W)).left ≫
        (Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj D.over)).hom ≫
          D.transitionPullbackIso.inv ≫ pullback.fst (D.over.hom ≫ f) f := by
  have hΦ : D.transitionPullbackIso.inv =
      (Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj D.over)).inv ≫
        D.transition.inv.left.left ≫
          (Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f)).hom := by
    simp [transitionPullbackIso, DescentData.gluingPullbackIso]
  rw [hΦ]
  simp only [restrictOpenFstAux, Over.comp_left, Category.assoc, Iso.hom_inv_id_assoc,
    D.prodLeftIso_hom_pullbackFst]

/-- If `u ≫ v` factors through the open subset `U`, then `v` maps the image of `u` to `U`. -/
private lemma apply_mem_of_comp_eq_ι {V Y Z : Scheme.{u}} (U : V.Opens) (u : Y ⟶ Z) (v : Z ⟶ V)
    (p : Y ⟶ U.toScheme) (h : u ≫ v = p ≫ U.ι) (y : Y) : v (u y) ∈ U := by
  have h1 : U.ι (p y) ∈ Set.range U.ι := Set.mem_range_self _
  rw [Scheme.Opens.range_ι, ← Scheme.Hom.comp_apply, ← h] at h1
  simpa only [Scheme.Hom.comp_apply, SetLike.mem_coe] using h1

/-- The first component of a point of `W ×[S] X` lies in `W`. -/
lemma pullbackFst_prodLeftIso_mem
    (y : ((Over.map f).obj (D.restrictOpenObj W) ⨯ Over.mk f).left) :
    pullback.fst (D.over.hom ≫ f) f
        ((Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f)).hom
          ((prod.map (D.restrictOpenιMap W) (𝟙 (Over.mk f))).left y)) ∈ W :=
  apply_mem_of_comp_eq_ι W _ _ _ (D.prodMapιMap_left_comp_pullbackFst W) y

/-- The second component of a point of `X ×[S] W` lies in `W`. -/
lemma pullbackSnd_prodLeftIso_mem
    (y : (Over.mk f ⨯ (Over.map f).obj (D.restrictOpenObj W)).left) :
    pullback.snd f (D.over.hom ≫ f)
        ((Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj D.over)).hom
          ((prod.map (𝟙 (Over.mk f)) (D.restrictOpenιMap W)).left y)) ∈ W :=
  apply_mem_of_comp_eq_ι W _ _ _ (D.prodMapιMap_left_comp_pullbackSnd W) y

/-- The image of `restrictOpenSndAux` lies in `W`, for `W` invariant. -/
lemma range_restrictOpenSndAux_le (hW : D.IsTransitionInvariant W) :
    Set.range (D.restrictOpenSndAux W).left ⊆ Set.range W.ι := by
  rw [Set.range_subset_iff, Scheme.Opens.range_ι]
  intro x
  have hsnd := D.mem_of_isTransitionInvariant W hW _ (D.pullbackFst_prodLeftIso_mem W x)
  rw [D.restrictOpenSndAux_left W]
  simpa only [Scheme.Hom.comp_apply, SetLike.mem_coe] using hsnd

/-- The image of `restrictOpenFstAux` lies in `W`, for `W` invariant. -/
lemma range_restrictOpenFstAux_le (hW : D.IsTransitionInvariant W) :
    Set.range (D.restrictOpenFstAux W).left ⊆ Set.range W.ι := by
  rw [Set.range_subset_iff, Scheme.Opens.range_ι]
  intro x
  have hfst := D.mem_of_isTransitionInvariant' W hW _ (D.pullbackSnd_prodLeftIso_mem W x)
  rw [D.restrictOpenFstAux_left W]
  simpa only [Scheme.Hom.comp_apply, SetLike.mem_coe] using hfst

/-! ### The restricted gluing map -/

/-- The morphism of schemes `W ×[S] X ⟶ W` given by `φ`. -/
def restrictOpenSndLeft (hW : D.IsTransitionInvariant W) :
    ((Over.map f).obj (D.restrictOpenObj W) ⨯ Over.mk f).left ⟶ W.toScheme :=
  IsOpenImmersion.lift W.ι (D.restrictOpenSndAux W).left (D.range_restrictOpenSndAux_le W hW)

/-- The morphism `restrictOpenSndLeft` followed by the inclusion is `restrictOpenSndAux`. -/
@[reassoc (attr := simp)]
lemma restrictOpenSndLeft_comp_ι (hW : D.IsTransitionInvariant W) :
    D.restrictOpenSndLeft W hW ≫ W.ι = (D.restrictOpenSndAux W).left :=
  IsOpenImmersion.lift_fac _ _ _

/-- The morphism of schemes `X ×[S] W ⟶ W` given by `φ⁻¹`. -/
def restrictOpenFstLeft (hW : D.IsTransitionInvariant W) :
    (Over.mk f ⨯ (Over.map f).obj (D.restrictOpenObj W)).left ⟶ W.toScheme :=
  IsOpenImmersion.lift W.ι (D.restrictOpenFstAux W).left (D.range_restrictOpenFstAux_le W hW)

/-- The morphism `restrictOpenFstLeft` followed by the inclusion is `restrictOpenFstAux`. -/
@[reassoc (attr := simp)]
lemma restrictOpenFstLeft_comp_ι (hW : D.IsTransitionInvariant W) :
    D.restrictOpenFstLeft W hW ≫ W.ι = (D.restrictOpenFstAux W).left :=
  IsOpenImmersion.lift_fac _ _ _

/-- The morphism `W ×[S] X ⟶ W` over `S` given by `φ`. -/
def restrictOpenSnd (hW : D.IsTransitionInvariant W) :
    (Over.map f).obj (D.restrictOpenObj W) ⨯ Over.mk f ⟶
      (Over.map f).obj (D.restrictOpenObj W) :=
  Over.homMk (D.restrictOpenSndLeft W hW) <| by
    simpa using Over.w (D.restrictOpenSndAux W)

/-- The morphism `X ×[S] W ⟶ W` over `S` given by `φ⁻¹`. -/
def restrictOpenFst (hW : D.IsTransitionInvariant W) :
    Over.mk f ⨯ (Over.map f).obj (D.restrictOpenObj W) ⟶
      (Over.map f).obj (D.restrictOpenObj W) :=
  Over.homMk (D.restrictOpenFstLeft W hW) <| by
    simpa using Over.w (D.restrictOpenFstAux W)

/-- The morphism `restrictOpenSnd` followed by the inclusion is `restrictOpenSndAux`. -/
@[reassoc (attr := simp)]
lemma restrictOpenSnd_comp_ιMap (hW : D.IsTransitionInvariant W) :
    D.restrictOpenSnd W hW ≫ D.restrictOpenιMap W = D.restrictOpenSndAux W :=
  Over.OverMorphism.ext (D.restrictOpenSndLeft_comp_ι W hW)

/-- The morphism `restrictOpenFst` followed by the inclusion is `restrictOpenFstAux`. -/
@[reassoc (attr := simp)]
lemma restrictOpenFst_comp_ιMap (hW : D.IsTransitionInvariant W) :
    D.restrictOpenFst W hW ≫ D.restrictOpenιMap W = D.restrictOpenFstAux W :=
  Over.OverMorphism.ext (D.restrictOpenFstLeft_comp_ι W hW)

/-- The restriction `W ×[S] X ⟶ X ×[S] W` of `φ`. -/
def restrictOpenGluing (hW : D.IsTransitionInvariant W) :
    (Over.map f).obj (D.restrictOpenObj W) ⨯ Over.mk f ⟶
      Over.mk f ⨯ (Over.map f).obj (D.restrictOpenObj W) :=
  prod.lift (prod.map (D.restrictOpenιMap W) (𝟙 (Over.mk f)) ≫ D.transition.hom.left ≫ prod.fst)
    (D.restrictOpenSnd W hW)

/-- The restriction `X ×[S] W ⟶ W ×[S] X` of `φ⁻¹`. -/
def restrictOpenGluingInv (hW : D.IsTransitionInvariant W) :
    Over.mk f ⨯ (Over.map f).obj (D.restrictOpenObj W) ⟶
      (Over.map f).obj (D.restrictOpenObj W) ⨯ Over.mk f :=
  prod.lift (D.restrictOpenFst W hW)
    (prod.map (𝟙 (Over.mk f)) (D.restrictOpenιMap W) ≫ D.transition.inv.left ≫ prod.snd)

/-- The morphism `restrictOpenGluing` is compatible with `φ`. -/
lemma restrictOpenGluing_comp (hW : D.IsTransitionInvariant W) :
    D.restrictOpenGluing W hW ≫ prod.map (𝟙 (Over.mk f)) (D.restrictOpenιMap W) =
      prod.map (D.restrictOpenιMap W) (𝟙 (Over.mk f)) ≫ D.transition.hom.left := by
  apply prod.hom_ext <;> simp [restrictOpenGluing]

/-- The morphism `restrictOpenGluingInv` is compatible with `φ⁻¹`. -/
lemma restrictOpenGluingInv_comp (hW : D.IsTransitionInvariant W) :
    D.restrictOpenGluingInv W hW ≫ prod.map (D.restrictOpenιMap W) (𝟙 (Over.mk f)) =
      prod.map (𝟙 (Over.mk f)) (D.restrictOpenιMap W) ≫ D.transition.inv.left := by
  apply prod.hom_ext <;> simp [restrictOpenGluingInv]

/-! ### The restricted gluing map is an isomorphism over `X ×_S X` -/

/-- The isomorphism `φ⁻¹` is compatible with the first projections to `X`. -/
@[reassoc]
lemma transition_inv_fst_structureMap :
    D.transition.inv.left ≫ prod.fst ≫ structureMap f D.over = prod.fst := by
  simpa using congrArg (fun g ↦ g ≫ prod.fst) (Over.w D.transition.inv)

/-- The isomorphism `φ⁻¹` is compatible with the second projections to `X`. -/
@[reassoc]
lemma transition_inv_snd :
    D.transition.inv.left ≫ prod.snd = prod.snd ≫ structureMap f D.over := by
  simpa using congrArg (fun g ↦ g ≫ prod.snd) (Over.w D.transition.inv)

/-- The composite of `restrictOpenSnd` with the morphism to `X` is the second projection. -/
@[reassoc (attr := simp)]
lemma restrictOpenSnd_comp_structureMap (hW : D.IsTransitionInvariant W) :
    D.restrictOpenSnd W hW ≫ structureMap f (D.restrictOpenObj W) = prod.snd := by
  rw [← D.restrictOpenιMap_comp_structureMap W, ← Category.assoc,
    D.restrictOpenSnd_comp_ιMap W hW]
  simp

/-- The composite of `restrictOpenFst` with the morphism to `X` is the first projection. -/
@[reassoc (attr := simp)]
lemma restrictOpenFst_comp_structureMap (hW : D.IsTransitionInvariant W) :
    D.restrictOpenFst W hW ≫ structureMap f (D.restrictOpenObj W) = prod.fst := by
  rw [← D.restrictOpenιMap_comp_structureMap W, ← Category.assoc,
    D.restrictOpenFst_comp_ιMap W hW]
  simp [D.transition_inv_fst_structureMap]

/-- The morphism `restrictOpenGluing` lies over `X ×[S] X`. -/
lemma restrictOpenGluing_over (hW : D.IsTransitionInvariant W) :
    D.restrictOpenGluing W hW ≫
        prod.map (𝟙 (Over.mk f)) (structureMap f (D.restrictOpenObj W)) =
      prod.map (structureMap f (D.restrictOpenObj W)) (𝟙 (Over.mk f)) := by
  apply prod.hom_ext <;> simp [restrictOpenGluing]

/-- The morphism `restrictOpenGluingInv` lies over `X ×[S] X`. -/
lemma restrictOpenGluingInv_over (hW : D.IsTransitionInvariant W) :
    D.restrictOpenGluingInv W hW ≫
        prod.map (structureMap f (D.restrictOpenObj W)) (𝟙 (Over.mk f)) =
      prod.map (𝟙 (Over.mk f)) (structureMap f (D.restrictOpenObj W)) := by
  apply prod.hom_ext <;> simp [restrictOpenGluingInv, D.transition_inv_snd]

/-- The morphism `restrictOpenGluing` followed by `restrictOpenGluingInv` is the identity. -/
lemma restrictOpenGluing_hom_inv (hW : D.IsTransitionInvariant W) :
    D.restrictOpenGluing W hW ≫ D.restrictOpenGluingInv W hW =
      𝟙 ((Over.map f).obj (D.restrictOpenObj W) ⨯ Over.mk f) := by
  rw [← cancel_mono (prod.map (D.restrictOpenιMap W) (𝟙 (Over.mk f))), Category.assoc,
    D.restrictOpenGluingInv_comp W hW, ← Category.assoc, D.restrictOpenGluing_comp W hW,
    Category.assoc, ← Over.comp_left, Iso.hom_inv_id]
  simp

/-- The morphism `restrictOpenGluingInv` followed by `restrictOpenGluing` is the identity. -/
lemma restrictOpenGluingInv_hom (hW : D.IsTransitionInvariant W) :
    D.restrictOpenGluingInv W hW ≫ D.restrictOpenGluing W hW =
      𝟙 (Over.mk f ⨯ (Over.map f).obj (D.restrictOpenObj W)) := by
  rw [← cancel_mono (prod.map (𝟙 (Over.mk f)) (D.restrictOpenιMap W)), Category.assoc,
    D.restrictOpenGluing_comp W hW, ← Category.assoc, D.restrictOpenGluingInv_comp W hW,
    Category.assoc, ← Over.comp_left, Iso.inv_hom_id]
  simp

/-- The restriction of `φ` to `W`, as an isomorphism over `X ×[S] X`. -/
def restrictOpenTransition (hW : D.IsTransitionInvariant W) :
    Over.mk (prod.map (structureMap f (D.restrictOpenObj W)) (𝟙 (Over.mk f))) ≅
      Over.mk (prod.map (𝟙 (Over.mk f)) (structureMap f (D.restrictOpenObj W))) where
  hom := Over.homMk (D.restrictOpenGluing W hW) (D.restrictOpenGluing_over W hW)
  inv := Over.homMk (D.restrictOpenGluingInv W hW) (D.restrictOpenGluingInv_over W hW)
  hom_inv_id := Over.OverMorphism.ext (D.restrictOpenGluing_hom_inv W hW)
  inv_hom_id := Over.OverMorphism.ext (D.restrictOpenGluingInv_hom W hW)

/-- The restriction of `φ` to `W` satisfies the cocycle condition. -/
lemma restrictOpen_cocycle (hW : D.IsTransitionInvariant W) :
    prod.map (D.restrictOpenGluing W hW) (𝟙 (Over.mk f)) ≫
        prodMapLastTwo (D.restrictOpenGluing W hW) =
      prodMapFirstThird (D.restrictOpenGluing W hW) := by
  have hE : prod.map (D.restrictOpenιMap W) (𝟙 (Over.mk f)) ≫ D.transition.hom.left =
      D.restrictOpenGluing W hW ≫ prod.map (𝟙 (Over.mk f)) (D.restrictOpenιMap W) :=
    (D.restrictOpenGluing_comp W hW).symm
  have hnat1 := prodMapLastTwo_naturality (𝟙 (Over.mk f)) (D.restrictOpenιMap W)
    (𝟙 (Over.mk f)) (𝟙 (Over.mk f)) (D.restrictOpenιMap W)
    (D.restrictOpenGluing W hW) D.transition.hom.left hE
  have hnat2 := prodMapFirstThird_naturality (D.restrictOpenιMap W) (𝟙 (Over.mk f))
    (𝟙 (Over.mk f)) (𝟙 (Over.mk f)) (D.restrictOpenιMap W)
    (D.restrictOpenGluing W hW) D.transition.hom.left hE
  rw [← cancel_mono (prod.map (prod.map (𝟙 (Over.mk f)) (𝟙 (Over.mk f)))
    (D.restrictOpenιMap W)), Category.assoc, ← hnat1, ← hnat2, ← Category.assoc,
    prod.map_map, Category.comp_id, ← hE, prod.map_comp_id, Category.assoc,
    D.cocycle_triangle]

/-! ### The restricted descent datum -/

/-- The restriction of a descent datum `(V, φ)` to an invariant open subset `W` of `V`. -/
def restrictOpen (hW : D.IsTransitionInvariant W) : DescentDatum f :=
  mk' (D.restrictOpenObj W) (D.restrictOpenTransition W hW) (D.restrictOpen_cocycle W hW)

/-- The scheme of `restrictOpen` is `W`. -/
@[simp]
lemma restrictOpen_over (hW : D.IsTransitionInvariant W) :
    (D.restrictOpen W hW).over = Over.mk (W.ι ≫ D.over.hom) := rfl

/-- The gluing isomorphism of `restrictOpen` is `restrictOpenTransition`. -/
@[simp]
lemma restrictOpen_transition (hW : D.IsTransitionInvariant W) :
    (D.restrictOpen W hW).transition = D.restrictOpenTransition W hW := rfl

/-- The gluing isomorphism of `restrictOpen` is compatible with `φ`. -/
lemma restrictOpen_transition_hom_left (hW : D.IsTransitionInvariant W) :
    (D.restrictOpen W hW).transition.hom.left ≫
        prod.map (𝟙 (Over.mk f)) (D.restrictOpenιMap W) =
      prod.map (D.restrictOpenιMap W) (𝟙 (Over.mk f)) ≫ D.transition.hom.left :=
  D.restrictOpenGluing_comp W hW

end DescentDatum

end AlgebraicGeometry
