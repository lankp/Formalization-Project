/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/Morphisms/DescentFullyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.Descent.Germs.EffectiveDescentData

/-!
# Sections of étale morphisms and canonical descent data

## Main results

* `AlgebraicGeometry.isOpenImmersion_of_section_of_etale`: a section of an étale morphism is an open
  immersion.
* `AlgebraicGeometry.DescentData.canonical_gluingPullbackIso_hom_snd_fst`: the gluing isomorphism of
  the canonical descent datum of a scheme over `S` exchanges the two projections.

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

/-- The gluing isomorphism of the trivial descent datum exchanges the two projections. -/
private theorem trivial_gluingPullbackIso_hom_snd (U : Over S) :
    let D := (trivialFunctor S).obj U
    (D.gluingPullbackIso () ()).hom ≫ pullback.snd (𝟙 S) ((D.obj ()).hom ≫ 𝟙 S) =
      pullback.fst ((D.obj ()).hom ≫ 𝟙 S) (𝟙 S) := by
  dsimp only
  let D := (trivialFunctor S).obj U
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

/-- The gluing isomorphism of the canonical descent datum of a scheme over `S` exchanges the two
projections. -/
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
  have h := congrArg (fun k ↦ k ≫ pullback.snd (𝟙 S) ((D.obj ()).hom ≫ 𝟙 S)) (P.gluing D)
  simp only [Category.assoc, P.targetMap_snd] at h
  rw [trivial_gluingPullbackIso_hom_snd U] at h
  rw [P.sourceMap_fst D] at h
  simpa [D, trivialFunctor, gluingPullbackIso] using h

end DescentData

end AlgebraicGeometry
