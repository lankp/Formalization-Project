/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Scheme/CanonicalInvariantOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.Descent.Scheme.RestrictOpen
public import SchemeTheory.Schemes.PreimageComp

/-!
# The scheme of a canonical descent datum

Let `f : X ⟶ S` be a morphism of schemes and `U` a scheme over `S`.

## Main definitions

* `AlgebraicGeometry.DescentData.canonicalOverIso`: the scheme of the canonical descent datum of `U`
  is `U ×[S] X`.
* `AlgebraicGeometry.DescentData.canonicalProj`: its projection to `U`.

## Main results

* `AlgebraicGeometry.DescentData.canonical_transition_comp_canonicalProj`: the gluing isomorphism is
  compatible with the projection to `U`.
* `AlgebraicGeometry.DescentData.isPullback_canonicalProj`: the square of the projection to `U` and
  the morphism to `X` is cartesian.
* `AlgebraicGeometry.DescentData.preimage_transition_snd_eq_preimage_fst`: an invariant open subset
  has equal preimages under the two morphisms from `V ×[S] X` to `V`.

## References

* [Stacks Project, Tag 023Y](https://stacks.math.columbia.edu/tag/023Y)
* [Stacks Project, Tag 023Z](https://stacks.math.columbia.edu/tag/023Z)
* [Stacks Project, Tag 0AP4](https://stacks.math.columbia.edu/tag/0AP4)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory Limits

namespace DescentData

variable {S X : Scheme.{u}}

/-! ### The gluing isomorphism of a trivial descent datum -/

/-- The gluing isomorphism of the trivial descent datum of `U` followed by the projection to `U` is
the projection to `U`. -/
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

/-- The scheme over `X` of the canonical descent datum of `U` is the base change `U ×[S] X`. -/
def canonicalOverIso (f : X ⟶ S) (U : Over S) :
    DescentDatum.over ((canonicalFunctor f).obj U) ≅ (Over.pullback f).obj U :=
  (pullbackFunctor (𝟙 S) f (𝟙 S) f rfl).objIso ((trivialFunctor S).obj U)

/-- The projection to `U` of the scheme of the canonical descent datum of `U`. -/
def canonicalProj (f : X ⟶ S) (U : Over S) :
    (DescentDatum.over ((canonicalFunctor f).obj U)).left ⟶ U.left :=
  (canonicalOverIso f U).hom.left ≫ pullback.fst U.hom f

/-- The projection to `U` is surjective. -/
instance surjective_canonicalProj (f : X ⟶ S) [Surjective f] (U : Over S) :
    Surjective (canonicalProj f U) :=
  inferInstanceAs (Surjective ((canonicalOverIso f U).hom.left ≫ pullback.fst U.hom f))

/-- The projection to `U` is flat. -/
instance flat_canonicalProj (f : X ⟶ S) [Flat f] (U : Over S) :
    Flat (canonicalProj f U) :=
  inferInstanceAs (Flat ((canonicalOverIso f U).hom.left ≫ pullback.fst U.hom f))

/-- The projection to `U` is quasi-compact. -/
instance quasiCompact_canonicalProj (f : X ⟶ S) [QuasiCompact f] (U : Over S) :
    QuasiCompact (canonicalProj f U) :=
  inferInstanceAs (QuasiCompact ((canonicalOverIso f U).hom.left ≫ pullback.fst U.hom f))

/-! ### The gluing isomorphism of a canonical datum commutes with the projection -/

/-- The gluing isomorphism of the canonical descent datum of `U` is compatible with the projection
to `U`. -/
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

/-- The scheme of the canonical descent datum of `U` is the fibre product of `U` and `X` over
`S`. -/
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

/-- An invariant open subset `W` of the scheme `V` of a descent datum has the same preimage under
the first projection of `V ×[S] X` and under the gluing isomorphism followed by the projection of
`X ×[S] V` to `V`. -/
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

end DescentData

end AlgebraicGeometry
