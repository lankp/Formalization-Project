/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineBaseLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.ExtremalEpi
public import SchemeTheory.Descent.Scheme.DescendedScheme
public import SchemeTheory.Descent.Scheme.InvariantOpenFromBase

/-!
# Effectivity of descent data over an open of the base

Let `f : X ⟶ S` be a morphism of schemes, `D` a descent datum relative to `f` on a scheme `V` over
`X`, and `U` an open of `S`.  The restriction of `D` to the part of `V` over `U` is effective if the
restriction of `D` along `U ⟶ S` is.

## Main definitions

* `AlgebraicGeometry.DescentDatum.restrictBaseOpen`: the restriction of a descent datum to an open
  of the base.
* `AlgebraicGeometry.DescentDatum.restrictBaseOpenIso`: its scheme is the part of `V` over `U`.
* `AlgebraicGeometry.DescentDatum.Descended.ofRestrictBaseOpen`: a descended scheme for it is one
  for the restriction of `D` to that part.

## Main results

* `AlgebraicGeometry.DescentDatum.isPullback_restrictBaseOpenCompare`: the sources of the two gluing
  isomorphisms agree.

## References

* [Stacks Project, Tag 0AP4](https://stacks.math.columbia.edu/tag/0AP4)
* [Stacks Project, Tag 023Y](https://stacks.math.columbia.edu/tag/023Y)
* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory Limits

namespace DescentDatum

section BaseRestriction

variable {S X : Scheme.{u}}

/-- The pullback functor on descent data for the restriction of `f` to an open `U` of `S`. -/
def baseOpenPullbackFunctor (f : X ⟶ S) (U : S.Opens) :
    DescentData.PullbackFunctor f (f ∣_ U) U.ι (f ⁻¹ᵁ U).ι (morphismRestrict_ι f U).symm :=
  DescentData.pullbackFunctor f (f ∣_ U) U.ι (f ⁻¹ᵁ U).ι (morphismRestrict_ι f U).symm

variable {f : X ⟶ S} (D : DescentDatum f) (U : S.Opens)

/-- The restriction of the descent datum `D` to an open `U` of `S`. -/
@[reducible]
def restrictBaseOpen : DescentDatum (f ∣_ U) :=
  (baseOpenPullbackFunctor f U).functor.obj D

/-- The projection from the scheme of the restriction of `D` to that of `D`. -/
def restrictBaseOpenProj : (D.restrictBaseOpen U).over.left ⟶ D.over.left :=
  ((baseOpenPullbackFunctor f U).objIso D).hom.left ≫ pullback.fst D.over.hom (f ⁻¹ᵁ U).ι

/-- The scheme of the restriction of `D` is the fibre product `f⁻¹(U) ×_X V`. -/
theorem isPullback_restrictBaseOpenProj :
    IsPullback (D.restrictBaseOpenProj U) (D.restrictBaseOpen U).over.hom D.over.hom
      (f ⁻¹ᵁ U).ι := by
  refine (IsPullback.of_hasPullback D.over.hom (f ⁻¹ᵁ U).ι).of_iso'
    ((Over.forget _).mapIso ((baseOpenPullbackFunctor f U).objIso D)) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · exact Category.comp_id (D.restrictBaseOpenProj U)
  · rw [Iso.refl_hom, Category.comp_id]
    exact Over.w ((baseOpenPullbackFunctor f U).objIso D).hom

/-- The projection `restrictBaseOpenProj` is compatible with the structure morphisms. -/
theorem restrictBaseOpenProj_comp_over_hom :
    D.restrictBaseOpenProj U ≫ D.over.hom =
      (D.restrictBaseOpen U).over.hom ≫ (f ⁻¹ᵁ U).ι :=
  (D.isPullback_restrictBaseOpenProj U).w

/-! ### The scheme of the restriction -/

/-- The part of `V` over `U` is the fibre product `f⁻¹(U) ×_X V`. -/
theorem isPullback_preimage_base_ι :
    IsPullback ((D.over.hom ≫ f) ⁻¹ᵁ U).ι (D.over.hom ∣_ (f ⁻¹ᵁ U)) D.over.hom (f ⁻¹ᵁ U).ι :=
  (isPullback_morphismRestrict D.over.hom (f ⁻¹ᵁ U)).flip

/-- The part of `V` over `U` is the scheme of the restriction of `D`. -/
def restrictBaseOpenIso :
    ((D.over.hom ≫ f) ⁻¹ᵁ U).toScheme ≅ (D.restrictBaseOpen U).over.left :=
  (D.isPullback_preimage_base_ι U).isoPullback ≪≫
    (D.isPullback_restrictBaseOpenProj U).isoPullback.symm

/-- The isomorphism `restrictBaseOpenIso` preserves the morphisms to `V`. -/
@[reassoc (attr := simp)]
lemma restrictBaseOpenIso_hom_comp_proj :
    (D.restrictBaseOpenIso U).hom ≫ D.restrictBaseOpenProj U = ((D.over.hom ≫ f) ⁻¹ᵁ U).ι := by
  simp [restrictBaseOpenIso]

/-! ### The gluing isomorphism of the restriction -/

/-- The first projection of the map between the sources of the gluing isomorphisms. -/
@[reassoc]
lemma baseOpenSourceMap_comp_fst :
    (baseOpenPullbackFunctor f U).sourceMap D ≫ pullback.fst (D.over.hom ≫ f) f =
      pullback.fst ((D.restrictBaseOpen U).over.hom ≫ f ∣_ U) (f ∣_ U) ≫
        D.restrictBaseOpenProj U :=
  (baseOpenPullbackFunctor f U).sourceMap_fst D

/-- The second projection of the map between the sources of the gluing isomorphisms. -/
@[reassoc]
lemma baseOpenSourceMap_comp_snd :
    (baseOpenPullbackFunctor f U).sourceMap D ≫ pullback.snd (D.over.hom ≫ f) f =
      pullback.snd ((D.restrictBaseOpen U).over.hom ≫ f ∣_ U) (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι :=
  (baseOpenPullbackFunctor f U).sourceMap_snd D

/-- The second projection of the map between the targets of the gluing isomorphisms. -/
@[reassoc]
lemma baseOpenTargetMap_comp_snd :
    (baseOpenPullbackFunctor f U).targetMap D ≫ pullback.snd f (D.over.hom ≫ f) =
      pullback.snd (f ∣_ U) ((D.restrictBaseOpen U).over.hom ≫ f ∣_ U) ≫
        D.restrictBaseOpenProj U :=
  (baseOpenPullbackFunctor f U).targetMap_snd D

/-- The gluing isomorphisms of `D` and of its restriction are compatible. -/
lemma baseOpen_gluing :
    (baseOpenPullbackFunctor f U).sourceMap D ≫ D.transitionPullbackIso.hom =
      (D.restrictBaseOpen U).transitionPullbackIso.hom ≫
        (baseOpenPullbackFunctor f U).targetMap D :=
  ((baseOpenPullbackFunctor f U).gluing D).symm

/-- The map `homSourceMap g` preserves the projection to `X`. -/
@[reassoc]
lemma homSourceMap_comp_snd {D E : DescentDatum f} (g : D ⟶ E) :
    homSourceMap g ≫ pullback.snd (E.over.hom ≫ f) f = pullback.snd (D.over.hom ≫ f) f :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-! ### Descent data isomorphic to the restriction -/

section Comparison

variable {D' : DescentDatum f} (i : D' ⟶ D)
  (e : D'.over.left ≅ (D.restrictBaseOpen U).over.left)
  (he : e.hom ≫ D.restrictBaseOpenProj U = (i.hom ()).left)

include he in
/-- The inverse of `e` followed by `i` is the projection. -/
lemma restrictBaseOpenCompare_inv_comp_hom_left :
    e.inv ≫ (i.hom ()).left = D.restrictBaseOpenProj U := by
  rw [← he, Iso.inv_hom_id_assoc]

include he in
/-- The inverse of `e` is compatible with the structure morphisms. -/
lemma restrictBaseOpenCompare_inv_comp_over_hom :
    e.inv ≫ D'.over.hom = (D.restrictBaseOpen U).over.hom ≫ (f ⁻¹ᵁ U).ι := by
  rw [← Over.w (i.hom ()), ← Category.assoc,
    D.restrictBaseOpenCompare_inv_comp_hom_left U i e he,
    D.restrictBaseOpenProj_comp_over_hom U]

include he in
/-- The isomorphism `e` is compatible with the structure morphisms. -/
lemma restrictBaseOpenCompare_hom_comp_over_hom :
    e.hom ≫ (D.restrictBaseOpen U).over.hom ≫ (f ⁻¹ᵁ U).ι = D'.over.hom := by
  rw [← D.restrictBaseOpenCompare_inv_comp_over_hom U i e he, Iso.hom_inv_id_assoc]

include he in
/-- The source of the gluing isomorphism of the restriction of `D` is that of the gluing
isomorphism of `D'`. -/
theorem isPullback_restrictBaseOpenCompare :
    IsPullback
      (pullback.fst ((D.restrictBaseOpen U).over.hom ≫ f ∣_ U) (f ∣_ U) ≫ e.inv)
      (pullback.snd ((D.restrictBaseOpen U).over.hom ≫ f ∣_ U) (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι)
      (D'.over.hom ≫ f) f := by
  refine ((IsPullback.of_hasPullback ((D.restrictBaseOpen U).over.hom ≫ f ∣_ U)
      (f ∣_ U)).flip.paste_horiz (isPullback_morphismRestrict f U).flip).flip.of_iso
    (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_ (by simp)
  simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
  calc ((D.restrictBaseOpen U).over.hom ≫ f ∣_ U) ≫ U.ι
      = (D.restrictBaseOpen U).over.hom ≫ (f ⁻¹ᵁ U).ι ≫ f := by
        rw [Category.assoc, morphismRestrict_ι]
    _ = (e.inv ≫ D'.over.hom) ≫ f := by
        rw [← Category.assoc, ← D.restrictBaseOpenCompare_inv_comp_over_hom U i e he]
    _ = e.inv ≫ D'.over.hom ≫ f := Category.assoc _ _ _

include he in
/-- The isomorphism between the sources of the gluing isomorphisms preserves the maps to the
source of that of `D`. -/
theorem restrictBaseOpenCompare_comp_homSourceMap :
    (D.isPullback_restrictBaseOpenCompare U i e he).isoPullback.hom ≫ homSourceMap i =
      (baseOpenPullbackFunctor f U).sourceMap D := by
  apply pullback.hom_ext
  · rw [Category.assoc, homSourceMap_comp_fst, ← Category.assoc,
      IsPullback.isoPullback_hom_fst, Category.assoc,
      D.restrictBaseOpenCompare_inv_comp_hom_left U i e he, D.baseOpenSourceMap_comp_fst U]
  · rw [Category.assoc, homSourceMap_comp_snd, IsPullback.isoPullback_hom_snd,
      D.baseOpenSourceMap_comp_snd U]

section Mono

variable [IsOpenImmersion (i.hom ()).left]

include he in
/-- The gluing isomorphisms of `D'` and of the restriction of `D` agree. -/
@[reassoc]
theorem restrictBaseOpenCompare_comp_transition :
    (D.isPullback_restrictBaseOpenCompare U i e he).isoPullback.hom ≫
        D'.transitionPullbackIso.hom ≫ pullback.snd f (D'.over.hom ≫ f) =
      (D.restrictBaseOpen U).transitionPullbackIso.hom ≫
        pullback.snd (f ∣_ U) ((D.restrictBaseOpen U).over.hom ≫ f ∣_ U) ≫ e.inv := by
  refine (cancel_mono (i.hom ()).left).mp (Eq.symm ?_)
  calc ((D.restrictBaseOpen U).transitionPullbackIso.hom ≫
        pullback.snd (f ∣_ U) ((D.restrictBaseOpen U).over.hom ≫ f ∣_ U) ≫ e.inv) ≫
          (i.hom ()).left
      = (D.restrictBaseOpen U).transitionPullbackIso.hom ≫
          (baseOpenPullbackFunctor f U).targetMap D ≫ pullback.snd f (D.over.hom ≫ f) := by
        rw [Category.assoc, Category.assoc,
          D.restrictBaseOpenCompare_inv_comp_hom_left U i e he, D.baseOpenTargetMap_comp_snd U]
    _ = (baseOpenPullbackFunctor f U).sourceMap D ≫ D.transitionPullbackIso.hom ≫
          pullback.snd f (D.over.hom ≫ f) := by
        rw [← Category.assoc, ← D.baseOpen_gluing U, Category.assoc]
    _ = (D.isPullback_restrictBaseOpenCompare U i e he).isoPullback.hom ≫
          homSourceMap i ≫ D.transitionPullbackIso.hom ≫
            pullback.snd f (D.over.hom ≫ f) := by
        rw [← D.restrictBaseOpenCompare_comp_homSourceMap U i e he, Category.assoc]
    _ = (D.isPullback_restrictBaseOpenCompare U i e he).isoPullback.hom ≫
          D'.transitionPullbackIso.hom ≫
            homTargetMap i ≫ pullback.snd f (D.over.hom ≫ f) := by
        rw [← Category.assoc (homSourceMap i), transitionPullbackIso_naturality i,
          Category.assoc]
    _ = ((D.isPullback_restrictBaseOpenCompare U i e he).isoPullback.hom ≫
          D'.transitionPullbackIso.hom ≫ pullback.snd f (D'.over.hom ≫ f)) ≫
            (i.hom ()).left := by
        rw [homTargetMap_comp_snd]
        simp only [Category.assoc]

include he in
/-- A descended scheme for the restriction of `D` to `U` is one for `D'`, over `S` through
`U ⟶ S`. -/
def Descended.ofRestrictBaseOpenOfIso (Q : (D.restrictBaseOpen U).Descended) : D'.Descended where
  base := Over.mk (Q.base.hom ≫ U.ι)
  proj := e.hom ≫ Q.proj
  isPullback :=
    ((Q.isPullback.flip.paste_vert (isPullback_morphismRestrict f U)).of_iso' e (Iso.refl _)
      (Iso.refl _) (Iso.refl _) (by simp)
      (by
        simp only [Iso.refl_hom, Category.comp_id]
        exact D.restrictBaseOpenCompare_hom_comp_over_hom U i e he)
      (by simp) (by simp)).flip
  proj_invariant := by
    refine (cancel_epi
      (D.isPullback_restrictBaseOpenCompare U i e he).isoPullback.hom).mp ?_
    simp only [D.restrictBaseOpenCompare_comp_transition_assoc U i e he,
      IsPullback.isoPullback_hom_fst_assoc, Category.assoc, Iso.inv_hom_id_assoc]
    exact Q.proj_invariant

end Mono

end Comparison

/-- A descended scheme for the restriction of `D` to `U` is one for the restriction of `D` to the
part of `V` over `U`. -/
def Descended.ofRestrictBaseOpen (Q : (D.restrictBaseOpen U).Descended) :
    (D.restrictOpen ((D.over.hom ≫ f) ⁻¹ᵁ U)
      (D.isTransitionInvariant_preimage_base U)).Descended :=
  Descended.ofRestrictBaseOpenOfIso D U
    (D.restrictOpenHom ((D.over.hom ≫ f) ⁻¹ᵁ U) (D.isTransitionInvariant_preimage_base U))
    (D.restrictBaseOpenIso U) (D.restrictBaseOpenIso_hom_comp_proj U) Q

end BaseRestriction

end DescentDatum

end AlgebraicGeometry

end
