/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/Morphisms/DescentFullyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.Descent.Germs.EffectiveDescentData
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Full faithfulness of étale descent

Let `f : X ⟶ S` be a morphism of schemes. Pulling back along `f` gives the canonical functor
`AlgebraicGeometry.etaleDescentFunctor f` from schemes étale over `S` to descent data relative
to `f` whose underlying `X`-scheme is étale. This file proves that the functor is faithful when
`f` is surjective, and fully faithful when `f` is submersive and every étale base change of `f`
is submersive.

## Main results

Three facts about étale morphisms are also proved:

* `AlgebraicGeometry.isOpenImmersion_of_section_of_etale`: a section of an étale morphism is an
  open immersion.

## Implementation notes

Submersiveness is `Topology.IsQuotientMap` on the underlying map, and the base change of `f`
along `g : U ⟶ S` is `CategoryTheory.Limits.pullback.snd f g`.

## References

* [Stacks Project, Tag 0BTJ](https://stacks.math.columbia.edu/tag/0BTJ)
* [Stacks Project, Tag 0BTK](https://stacks.math.columbia.edu/tag/0BTK)
* [Stacks Project, Tag 0BTL](https://stacks.math.columbia.edu/tag/0BTL)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

/-- A section of an étale morphism is an open immersion. -/
@[ega "IV 17.9.3"]
theorem isOpenImmersion_of_section_of_etale {X Y : Scheme.{u}} (p : X ⟶ Y) [Etale p] (s : Y ⟶ X)
    (hs : s ≫ p = 𝟙 Y) : IsOpenImmersion s := by
  have : Etale (s ≫ p) := hs ▸ inferInstance
  have : Etale s := Etale.of_comp s p
  have : IsSplitMono s := ⟨⟨p, hs⟩⟩
  exact IsOpenImmersion.of_flat_of_mono s

variable {X S : Scheme.{u}}

namespace DescentData

/-- On the canonical descent datum of an `S`-scheme, the gluing isomorphism exchanges the two
projections, read in the coordinates supplied by the pullback functor. -/
theorem canonical_gluingPullbackIso_hom_snd_fst (f : X ⟶ S)
    (P : PullbackFunctor (𝟙 S) f (𝟙 S) f (by simp)) (U : Over S) :
    let D := (trivialFunctor S).obj U
    ((P.functor.obj D).gluingPullbackIso () ()).hom ≫
        pullback.snd f (((P.functor.obj D).obj ()).hom ≫ f) ≫
          (P.objIso D).hom.left ≫ pullback.fst U.hom f =
      pullback.fst (((P.functor.obj D).obj ()).hom ≫ f) f ≫
        (P.objIso D).hom.left ≫ pullback.fst U.hom f := by
  dsimp only
  let D := (trivialFunctor S).obj U
  have htriv :
      (D.gluingPullbackIso () ()).hom ≫ pullback.snd (𝟙 S) ((D.obj ()).hom ≫ 𝟙 S) =
        pullback.fst ((D.obj ()).hom ≫ 𝟙 S) (𝟙 S) := by
    simp only [gluingPullbackIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Over.forget_map, Category.assoc]
    have hp := Over.prodLeftIsoPullback_hom_snd (Over.mk (𝟙 S))
      ((Over.map (𝟙 S)).obj (D.obj ()))
    change (((Over.mk (𝟙 S)).prodLeftIsoPullback ((Over.map (𝟙 S)).obj (D.obj ()))).hom ≫
        pullback.snd (𝟙 S) ((D.obj ()).hom ≫ 𝟙 S) = Over.Hom.left prod.snd) at hp
    rw [hp]
    have hb : Over.Hom.left (Over.Hom.left (D.gluing () ()).hom) ≫ Over.Hom.left prod.snd =
        Over.Hom.left prod.fst := by
      have hcat :
          (D.gluing () ()).hom.left ≫
              (prod.snd : Over.mk (𝟙 S) ⨯ ((Over.map (𝟙 S)).obj (D.obj ())) ⟶
                (Over.map (𝟙 S)).obj (D.obj ())) =
            (prod.fst : ((Over.map (𝟙 S)).obj (D.obj ())) ⨯ Over.mk (𝟙 S) ⟶
              (Over.map (𝟙 S)).obj (D.obj ())) := by
        simp [D, trivialFunctor]
      simpa only [Over.comp_left] using congrArg Over.Hom.left hcat
    rw [hb]
    have hi := Over.prodLeftIsoPullback_inv_fst ((Over.map (𝟙 S)).obj (D.obj ()))
      (Over.mk (𝟙 S))
    change (((Over.map (𝟙 S)).obj (D.obj ())).prodLeftIsoPullback (Over.mk (𝟙 S))).inv ≫
        Over.Hom.left prod.fst = pullback.fst ((D.obj ()).hom ≫ 𝟙 S) (𝟙 S) at hi
    exact hi
  have h := congrArg (fun k => k ≫ pullback.snd (𝟙 S) ((D.obj ()).hom ≫ 𝟙 S)) (P.gluing D)
  simp only [Category.assoc, P.targetMap_snd] at h
  rw [htriv] at h
  rw [P.sourceMap_fst D] at h
  simpa [D, trivialFunctor, gluingPullbackIso] using h

end DescentData

end AlgebraicGeometry

end
