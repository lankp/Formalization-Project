/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Scheme/CanonicalInvariantOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.DescentDatumSectionsPushout
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.Germs.EffectiveDescentData
public import SchemeTheory.Descent.Germs.PullbackFullyFaithful
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Basic
public import SchemeTheory.Descent.OpenSubsetSingleMorphism
public import SchemeTheory.Descent.Scheme.OpenSubDatum

/-!
# Invariant opens of a canonical descent datum

Let `f : X ⟶ S` be a surjective flat quasi-compact morphism of schemes and let `U` be a scheme
over `S`. The canonical descent datum of `U` relative to `f` carries the scheme `U ×_S X` over
`X`, and that scheme projects to `U`. An open of `U ×_S X` invariant under the gluing isomorphism
of the canonical datum is the preimage of a unique open of `U`; conversely every such preimage is
invariant, and the restriction of the canonical datum to it is the canonical datum of that open
of `U`, hence effective. Isomorphisms of such restrictions descend to isomorphisms over `S` of
the corresponding opens of the base.

## Main definitions

* `AlgebraicGeometry.DescentData.canonicalOverIso` identifies the scheme over `X` underlying
  the canonical descent datum of `U : Over S` with the base change `U ×_S X`.
* `AlgebraicGeometry.DescentData.canonicalProj` is the projection `U ×_S X ⟶ U` of that scheme
  to `U`, that is the base change of `f` along the structure morphism of `U`.
* `AlgebraicGeometry.DescentData.canonicalOpenSubHom` is the morphism of canonical descent
  data induced by an open subscheme of `U`. Its component is an open immersion, and its image
  is the preimage of that open under the projection.
* `AlgebraicGeometry.DescentData.canonicalRestrictOpenPreimageIso` identifies the canonical
  datum of an open `W₀ ⊆ U` with the restriction of the canonical datum of `U` to the preimage
  of `W₀`.
* `AlgebraicGeometry.DescentData.descendIso` descends an isomorphism of canonical descent data
  to an isomorphism of the schemes over `S` they come from. It is characterised by
  `AlgebraicGeometry.DescentData.canonicalFunctor_map_descendIso_hom` and
  `AlgebraicGeometry.DescentData.descendIso_eq`.
* `AlgebraicGeometry.DescentData.opensIsoOfRestrictOpenPreimageIso` descends an isomorphism of
  the restrictions of two canonical data to the preimages of opens `W₀ ⊆ U` and `W₀' ⊆ U'` to an
  isomorphism of `W₀` and `W₀'` over `S`.

## Main results

* `AlgebraicGeometry.DescentData.canonical_transition_comp_canonicalProj`: **the gluing
  isomorphism of a canonical descent datum commutes with the projection to `U`.**
* `AlgebraicGeometry.DescentData.isPullback_canonicalProj`: the projection to `U` and the
  structure morphism to `X` exhibit the canonical datum's scheme as `U ×_S X`.
* `AlgebraicGeometry.DescentData.preimage_transition_snd_eq_preimage_fst`: for an arbitrary
  descent datum, an invariant open has equal preimages along those two legs.

## Implementation notes

The identification of `V ×_S X` with `V ×_U V` is `CategoryTheory.IsPullback.of_right'` applied
to the horizontal pasting `V ×_S X ⟶ V ⟶ X` over `V ⟶ U ⟶ S`, whose outer square is the
defining pullback of `V ×_S X` and whose right-hand square is
`AlgebraicGeometry.DescentData.isPullback_canonicalProj`.

`AlgebraicGeometry.DescentData.canonicalOverIso` is definitionally the identity, so
`canonicalProj f U` is `CategoryTheory.Limits.pullback.fst U.hom f` on the nose
(`AlgebraicGeometry.DescentData.canonicalProj_eq_pullbackFst`). The instances on the projection
are stated with `inferInstanceAs` at the domain `pullback U.hom f`: instance search does not find
them at the domain `(DescentDatum.over ((canonicalFunctor f).obj U)).left`.

## References

* [Stacks Project, Tag 0AP4](https://stacks.math.columbia.edu/tag/0AP4)
* [Stacks Project, Tag 03N0](https://stacks.math.columbia.edu/tag/03N0)
* [Stacks Project, Tag 02W0](https://stacks.math.columbia.edu/tag/02W0)
* [Stacks Project, Tag 023Y](https://stacks.math.columbia.edu/tag/023Y)
* [Stacks Project, Tag 023Z](https://stacks.math.columbia.edu/tag/023Z)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory Limits

namespace DescentData

variable {S X : Scheme.{u}}

/-! ### The gluing isomorphism of a trivial descent datum -/

/-- The gluing isomorphism of the trivial descent datum of `U : Over S`, relative to the
one-member family `{𝟙 S}`, followed by the projection of `S ×_S U` to `U`, is the projection
of `U ×_S S` to `U`. It is the braiding, so it exchanges the two factors. -/
theorem trivialFunctor_gluingPullbackIso_hom_comp_snd (U : Over S) :
    (((trivialFunctor S).obj U).gluingPullbackIso () ()).hom ≫
        pullback.snd (𝟙 S) (U.hom ≫ 𝟙 S) =
      pullback.fst (U.hom ≫ 𝟙 S) (𝟙 S) := by
  have h2 := Over.prodLeftIsoPullback_hom_snd (Over.mk (𝟙 S)) ((Over.map (𝟙 S)).obj U)
  have h3 := Over.prodLeftIsoPullback_inv_fst ((Over.map (𝟙 S)).obj U) (Over.mk (𝟙 S))
  have key : (Over.prodLeftIsoPullback ((Over.map (𝟙 S)).obj U) (Over.mk (𝟙 S))).inv ≫
      (prod.braiding ((Over.map (𝟙 S)).obj U) (Over.mk (𝟙 S))).hom.left ≫
        ((Over.prodLeftIsoPullback (Over.mk (𝟙 S)) ((Over.map (𝟙 S)).obj U)).hom ≫
          pullback.snd (Over.mk (𝟙 S)).hom ((Over.map (𝟙 S)).obj U).hom) =
      pullback.fst ((Over.map (𝟙 S)).obj U).hom (Over.mk (𝟙 S)).hom := by
    rwa [h2, ← Over.comp_left, prod.braiding_hom, prod.lift_snd]
  have h1 : (((trivialFunctor S).obj U).gluingPullbackIso () ()).hom =
      (Over.prodLeftIsoPullback ((Over.map (𝟙 S)).obj U) (Over.mk (𝟙 S))).inv ≫
        (prod.braiding ((Over.map (𝟙 S)).obj U) (Over.mk (𝟙 S))).hom.left ≫
          (Over.prodLeftIsoPullback (Over.mk (𝟙 S)) ((Over.map (𝟙 S)).obj U)).hom := rfl
  rwa [h1, Category.assoc, Category.assoc]

/-! ### The canonical descent datum's scheme, and its projection to the base -/

/-- The scheme over `X` underlying the canonical descent datum of `U : Over S` relative to
`f : X ⟶ S`, identified with the base change `U ×_S X`. -/
def canonicalOverIso (f : X ⟶ S) (U : Over S) :
    DescentDatum.over ((canonicalFunctor f).obj U) ≅ (Over.pullback f).obj U :=
  (pullbackFunctor (𝟙 S) f (𝟙 S) f rfl).objIso ((trivialFunctor S).obj U)

/-- The projection `U ×_S X ⟶ U` of the scheme underlying the canonical descent datum of
`U : Over S` to `U`. It is the base change of `f` along the structure morphism of `U`,
transported along `AlgebraicGeometry.DescentData.canonicalOverIso`. -/
def canonicalProj (f : X ⟶ S) (U : Over S) :
    (DescentDatum.over ((canonicalFunctor f).obj U)).left ⟶ U.left :=
  (canonicalOverIso f U).hom.left ≫ pullback.fst U.hom f

/-- The identification of the canonical datum's scheme with `U ×_S X` is an isomorphism of
schemes, not merely of schemes over `X`. -/
instance isIso_canonicalOverIso_hom_left (f : X ⟶ S) (U : Over S) :
    IsIso ((canonicalOverIso f U).hom.left) :=
  inferInstanceAs (IsIso ((Over.forget X).map (canonicalOverIso f U).hom))

/-- The projection to `U` is surjective, being the base change of a surjective morphism. -/
instance surjective_canonicalProj (f : X ⟶ S) [Surjective f] (U : Over S) :
    Surjective (canonicalProj f U) :=
  inferInstanceAs (Surjective (pullback.fst U.hom f))

/-- The projection to `U` is flat, being the base change of a flat morphism. -/
instance flat_canonicalProj (f : X ⟶ S) [Flat f] (U : Over S) :
    Flat (canonicalProj f U) :=
  inferInstanceAs (Flat (pullback.fst U.hom f))

/-- The projection to `U` is quasi-compact, being the base change of a quasi-compact
morphism. -/
instance quasiCompact_canonicalProj (f : X ⟶ S) [QuasiCompact f] (U : Over S) :
    QuasiCompact (canonicalProj f U) :=
  inferInstanceAs (QuasiCompact (pullback.fst U.hom f))

/-! ### The gluing isomorphism of a canonical datum commutes with the projection -/

/-- **The gluing isomorphism of a canonical descent datum commutes with the projection to
`U`.** Composing `φ` with the projection of `X ×_S V` to `V` and then with `V ⟶ U` is the
projection of `V ×_S X` to `V` followed by `V ⟶ U`. -/
theorem canonical_transition_comp_canonicalProj (f : X ⟶ S) (U : Over S) :
    (DescentDatum.transitionPullbackIso ((canonicalFunctor f).obj U)).hom ≫
        pullback.snd f ((DescentDatum.over ((canonicalFunctor f).obj U)).hom ≫ f) ≫
          canonicalProj f U =
      pullback.fst ((DescentDatum.over ((canonicalFunctor f).obj U)).hom ≫ f) f ≫
        canonicalProj f U := by
  have hg : (DescentDatum.transitionPullbackIso ((canonicalFunctor f).obj U)).hom ≫
      (pullbackFunctor (𝟙 S) f (𝟙 S) f rfl).targetMap ((trivialFunctor S).obj U) =
        (pullbackFunctor (𝟙 S) f (𝟙 S) f rfl).sourceMap ((trivialFunctor S).obj U) ≫
          (((trivialFunctor S).obj U).gluingPullbackIso () ()).hom :=
    (pullbackFunctor (𝟙 S) f (𝟙 S) f rfl).gluing ((trivialFunctor S).obj U)
  have hsf : (pullbackFunctor (𝟙 S) f (𝟙 S) f rfl).sourceMap
        ((trivialFunctor S).obj U) ≫ pullback.fst (U.hom ≫ 𝟙 S) (𝟙 S) =
      pullback.fst ((DescentDatum.over ((canonicalFunctor f).obj U)).hom ≫ f) f ≫
        canonicalProj f U :=
    (pullbackFunctor (𝟙 S) f (𝟙 S) f rfl).sourceMap_fst ((trivialFunctor S).obj U)
  have hts : (pullbackFunctor (𝟙 S) f (𝟙 S) f rfl).targetMap
        ((trivialFunctor S).obj U) ≫ pullback.snd (𝟙 S) (U.hom ≫ 𝟙 S) =
      pullback.snd f ((DescentDatum.over ((canonicalFunctor f).obj U)).hom ≫ f) ≫
        canonicalProj f U :=
    (pullbackFunctor (𝟙 S) f (𝟙 S) f rfl).targetMap_snd ((trivialFunctor S).obj U)
  rw [← hts, ← Category.assoc, hg, Category.assoc,
    trivialFunctor_gluingPullbackIso_hom_comp_snd, hsf]

/-! ### `V ×_S X` is the self-fibre product of `V` over `U` -/

/-- The scheme underlying the canonical descent datum of `U` is the fibre product `U ×_S X`:
its projection to `U` and its structure morphism to `X` form a pullback square over `S`. -/
theorem isPullback_canonicalProj (f : X ⟶ S) (U : Over S) :
    IsPullback (DescentDatum.over ((canonicalFunctor f).obj U)).hom (canonicalProj f U)
      f U.hom := by
  have hw : (canonicalOverIso f U).hom.left ≫ pullback.snd U.hom f =
      (DescentDatum.over ((canonicalFunctor f).obj U)).hom := Over.w (canonicalOverIso f U).hom
  refine (IsPullback.of_iso_pullback ⟨?_⟩
    ((Over.forget X).mapIso (canonicalOverIso f U)) rfl hw).flip
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (fun k ↦ k ≫ f) hw

/-! ### Invariance as the equality of two preimages -/

variable {f : X ⟶ S}

/-- The preimage of a set under a composite of morphisms of schemes is the iterated preimage. -/
private theorem preimage_comp_base {Y Z T : Scheme.{u}} (g : Y ⟶ Z) (h : Z ⟶ T) (A : Set T) :
    (g ≫ h).base ⁻¹' A = g.base ⁻¹' (h.base ⁻¹' A) := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp]

/-- **Invariance of an open under the gluing isomorphism gives an equality of preimages.** For
an arbitrary descent datum `(V, φ)`, if an open `W ⊆ V` is invariant then its preimage along `φ`
followed by the projection of `X ×_S V` to `V` agrees with its preimage along the projection of
`V ×_S X` to `V`. -/
theorem preimage_transition_snd_eq_preimage_fst (D : DescentDatum f)
    (W : D.over.left.Opens) (hW : D.IsTransitionInvariant W) :
    (D.transitionPullbackIso.hom ≫ pullback.snd f (D.over.hom ≫ f)).base ⁻¹' (W : Set _) =
      (pullback.fst (D.over.hom ≫ f) f).base ⁻¹' (W : Set _) := by
  have hinj : Function.Injective D.transitionPullbackIso.hom.base :=
    (Scheme.homeoOfIso D.transitionPullbackIso).injective
  have hset : D.transitionPullbackIso.hom.base ''
      ((pullback.fst (D.over.hom ≫ f) f).base ⁻¹' (W : Set _)) =
      (pullback.snd f (D.over.hom ≫ f)).base ⁻¹' (W : Set _) := by
    simpa only [Scheme.Hom.coe_image, TopologicalSpace.Opens.map_coe] using
      TopologicalSpace.Opens.ext_iff.mp hW
  have h := congrArg (fun T ↦ D.transitionPullbackIso.hom.base ⁻¹' T) hset
  simp only [Set.preimage_image_eq _ hinj] at h
  rw [preimage_comp_base, ← h]

/-! ### The open sub-datum of a canonical datum cut out by an open of the base -/

/-- The inverse of `AlgebraicGeometry.DescentData.canonicalOverIso` is an isomorphism of
schemes, not merely of schemes over `X`. -/
instance isIso_canonicalOverIso_inv_left (f : X ⟶ S) (U : Over S) :
    IsIso ((canonicalOverIso f U).inv.left) :=
  inferInstanceAs (IsIso ((Over.forget X).map (canonicalOverIso f U).inv))

end DescentData

end AlgebraicGeometry

end
