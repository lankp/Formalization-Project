/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Scheme/OpenSubDatum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Scheme.RestrictOpen

/-!
# An open sub-datum of a descent datum is the restriction to an invariant open

Let `f : X ⟶ S` be a morphism of schemes and let `(V, φ)` be a descent datum relative to
`X/S`. A *morphism of descent data whose component is an open immersion* `ι : V' ⟶ V` is the
same thing as an invariant open `W ⊆ V` together with an identification of the datum upstairs
with `AlgebraicGeometry.DescentDatum.restrictOpen`. In particular, the existence of an effective
open sub-datum through a point of `V` is equivalent to the existence of an invariant open
neighbourhood of that point whose restricted datum is effective.

## Main definitions

* `AlgebraicGeometry.DescentDatum.homSourceMap` and
  `AlgebraicGeometry.DescentDatum.homTargetMap` are the two base changes along `f` of the
  component of a morphism of descent data, as maps `V ×_S X ⟶ V' ×_S X` and
  `X ×_S V ⟶ X ×_S V'` of literal fibre products.
* `AlgebraicGeometry.DescentDatum.restrictOpenHom` is the inclusion
  `D.restrictOpen W hW ⟶ D` of the restriction to an invariant open, as a morphism of descent
  data. Its component is the open immersion `W ⟶ V`.
* `AlgebraicGeometry.DescentDatum.overRestrictOpenIso` identifies the scheme over `X` carried
  by a descent datum mapping to `D` by an open immersion with the open subscheme of `V` cut out
  by the image of that open immersion.

## Main results

* `AlgebraicGeometry.DescentDatum.isTransitionInvariant_inf` and
  `AlgebraicGeometry.DescentDatum.isTransitionInvariant_top`: the invariant opens of `V` are
  closed under intersection and contain `V`.
* `AlgebraicGeometry.DescentDatum.isTransitionInvariant_preimage`: the preimage of an invariant
  open along a morphism of descent data is invariant.
* `AlgebraicGeometry.DescentDatum.transitionPullbackIso_naturality`: the compatibility square
  of a morphism of descent data, computed on the literal fibre products `V ×_S X` and
  `X ×_S V`.

## References

* [Stacks Project, Tag 0AP4](https://stacks.math.columbia.edu/tag/0AP4)
* [Stacks Project, Tag 023V](https://stacks.math.columbia.edu/tag/023V)
* [Stacks Project, Tag 023Z](https://stacks.math.columbia.edu/tag/023Z)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory Limits

/-! ### The image of a fibre product base changed along an open immersion -/

namespace DescentDatum

variable {S X : Scheme.{u}} {f : X ⟶ S} {D E : DescentDatum f}

/-! ### The compatibility square on the literal fibre products -/

/-- The structure morphism to `S` of the source of a morphism of descent data factors through
the component of that morphism. -/
lemma hom_left_comp_over_hom (g : D ⟶ E) :
    (D.over.hom ≫ f) ≫ 𝟙 S = (g.hom ()).left ≫ (E.over.hom ≫ f) := by
  rw [Category.comp_id, ← Category.assoc, Over.w]

/-- The component of a morphism of descent data, base changed along `f` in the first factor:
the map `V ×_S X ⟶ V' ×_S X`. -/
abbrev homSourceMap (g : D ⟶ E) :
    pullback (D.over.hom ≫ f) f ⟶ pullback (E.over.hom ≫ f) f :=
  pullback.map (D.over.hom ≫ f) f (E.over.hom ≫ f) f (g.hom ()).left (𝟙 X) (𝟙 S)
    (hom_left_comp_over_hom g) (by simp)

/-- The component of a morphism of descent data, base changed along `f` in the second factor:
the map `X ×_S V ⟶ X ×_S V'`. -/
abbrev homTargetMap (g : D ⟶ E) :
    pullback f (D.over.hom ≫ f) ⟶ pullback f (E.over.hom ≫ f) :=
  pullback.map f (D.over.hom ≫ f) f (E.over.hom ≫ f) (𝟙 X) (g.hom ()).left (𝟙 S)
    (by simp) (hom_left_comp_over_hom g)

/-- `AlgebraicGeometry.DescentDatum.homSourceMap` is the component of `g` in the first
factor. -/
@[reassoc]
lemma homSourceMap_comp_fst (g : D ⟶ E) :
    homSourceMap g ≫ pullback.fst (E.over.hom ≫ f) f =
      pullback.fst (D.over.hom ≫ f) f ≫ (g.hom ()).left :=
  pullback.lift_fst _ _ _

/-- `AlgebraicGeometry.DescentDatum.homTargetMap` is the component of `g` in the second
factor. -/
@[reassoc]
lemma homTargetMap_comp_snd (g : D ⟶ E) :
    homTargetMap g ≫ pullback.snd f (E.over.hom ≫ f) =
      pullback.snd f (D.over.hom ≫ f) ≫ (g.hom ()).left :=
  pullback.lift_snd _ _ _

/-- **The compatibility square of a morphism of descent data, on the literal fibre products.**
The gluing isomorphisms of `D` and `E` commute with the two base changes of the component of
`g` along `f`. -/
theorem transitionPullbackIso_naturality (g : D ⟶ E) :
    homSourceMap g ≫ E.transitionPullbackIso.hom =
      D.transitionPullbackIso.hom ≫ homTargetMap g := by
  set sD := Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f) with hsD
  set sE := Over.prodLeftIsoPullback ((Over.map f).obj E.over) (Over.mk f) with hsE
  set tD := Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj D.over) with htD
  set tE := Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj E.over) with htE
  have hs : homSourceMap g =
      sD.inv ≫ (prod.map ((Over.map f).map (g.hom ())) (𝟙 (Over.mk f))).left ≫ sE.hom := by
    simpa [hsD, hsE] using
      (DescentData.prodMap_left ((Over.map f).map (g.hom ())) (𝟙 (Over.mk f))).symm
  have ht : homTargetMap g =
      tD.inv ≫ (prod.map (𝟙 (Over.mk f)) ((Over.map f).map (g.hom ()))).left ≫ tE.hom := by
    simpa [htD, htE] using
      (DescentData.prodMap_left (𝟙 (Over.mk f)) ((Over.map f).map (g.hom ()))).symm
  have h' := congrArg (fun k => sD.inv ≫ k ≫ tE.hom)
    (congrArg Over.Hom.left (g.comm () ()))
  simpa [hs, ht, hsD, hsE, htD, htE, DescentData.gluingPullbackIso, DescentData.gluingIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Over.forget_map, Over.comp_left,
    Category.assoc] using h'

/-! ### Invariance is stable under intersection -/

variable (D) in
/-- **The intersection of two invariant opens is invariant.** -/
theorem isTransitionInvariant_inf {W₁ W₂ : D.over.left.Opens}
    (h₁ : D.IsTransitionInvariant W₁) (h₂ : D.IsTransitionInvariant W₂) :
    D.IsTransitionInvariant (W₁ ⊓ W₂) := by
  have hinj : Function.Injective D.transitionPullbackIso.hom.base :=
    (Scheme.homeoOfIso D.transitionPullbackIso).injective
  have e : ∀ W : D.over.left.Opens, D.IsTransitionInvariant W →
      D.transitionPullbackIso.hom.base ''
        ((pullback.fst (D.over.hom ≫ f) f).base ⁻¹' (W : Set _)) =
        (pullback.snd f (D.over.hom ≫ f)).base ⁻¹' (W : Set _) := fun W h ↦ by
    simpa only [Scheme.Hom.coe_image, TopologicalSpace.Opens.map_coe] using
      TopologicalSpace.Opens.ext_iff.mp h
  apply TopologicalSpace.Opens.ext
  simp only [Scheme.Hom.coe_image, TopologicalSpace.Opens.map_coe,
    TopologicalSpace.Opens.coe_inf, Set.preimage_inter]
  rw [Set.image_inter hinj, e W₁ h₁, e W₂ h₂]

/-! ### Invariance pulls back along a morphism of descent data -/

/-- **The preimage of an invariant open under a morphism of descent data is invariant.** -/
theorem isTransitionInvariant_preimage (g : D ⟶ E) {W : E.over.left.Opens}
    (hW : E.IsTransitionInvariant W) :
    D.IsTransitionInvariant ((g.hom ()).left ⁻¹ᵁ W) := by
  have hinv : D.transitionPullbackIso.inv ≫ homSourceMap g =
      homTargetMap g ≫ E.transitionPullbackIso.inv := by
    have h := congrArg (fun k ↦ D.transitionPullbackIso.inv ≫ k ≫
      E.transitionPullbackIso.inv) (transitionPullbackIso_naturality g)
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] using h
  calc D.transitionPullbackIso.hom ''ᵁ
        (pullback.fst (D.over.hom ≫ f) f ⁻¹ᵁ ((g.hom ()).left ⁻¹ᵁ W))
      = (D.transitionPullbackIso.inv ≫ pullback.fst (D.over.hom ≫ f) f ≫
          (g.hom ()).left) ⁻¹ᵁ W := by
        rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, Scheme.Hom.inv_preimage]
    _ = (homTargetMap g ≫ E.transitionPullbackIso.inv ≫
          pullback.fst (E.over.hom ≫ f) f) ⁻¹ᵁ W := by
        rw [← homSourceMap_comp_fst g, ← Category.assoc, hinv, Category.assoc]
    _ = homTargetMap g ⁻¹ᵁ (pullback.snd f (E.over.hom ≫ f) ⁻¹ᵁ W) := by
        rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, Scheme.Hom.inv_preimage, hW]
    _ = pullback.snd f (D.over.hom ≫ f) ⁻¹ᵁ ((g.hom ()).left ⁻¹ᵁ W) := by
        rw [← Scheme.Hom.comp_preimage, homTargetMap_comp_snd g, Scheme.Hom.comp_preimage]

/-! ### The restriction to an invariant open, as an open sub-datum -/

variable (D) in
/-- **The restriction of a descent datum to an invariant open, as an open sub-datum.** Its
component is the open immersion `W ⟶ V` of schemes over `X`. -/
def restrictOpenHom (W : D.over.left.Opens) (hW : D.IsTransitionInvariant W) :
    D.restrictOpen W hW ⟶ D where
  hom _ := D.restrictOpenι W
  comm _ _ := (D.restrictOpen_transition_hom_left W hW).symm

variable (D) in
/-- The component of `AlgebraicGeometry.DescentDatum.restrictOpenHom` is the open immersion
`W ⟶ V`. -/
@[simp]
lemma restrictOpenHom_hom_left (W : D.over.left.Opens) (hW : D.IsTransitionInvariant W) :
    ((D.restrictOpenHom W hW).hom ()).left = W.ι := rfl

/-- The component of `AlgebraicGeometry.DescentDatum.restrictOpenHom` is an open immersion. -/
instance isOpenImmersion_restrictOpenHom_hom_left (D : DescentDatum f)
    (W : D.over.left.Opens) (hW : D.IsTransitionInvariant W) :
    IsOpenImmersion ((D.restrictOpenHom W hW).hom ()).left :=
  inferInstanceAs (IsOpenImmersion W.ι)

end DescentDatum

end AlgebraicGeometry

end
