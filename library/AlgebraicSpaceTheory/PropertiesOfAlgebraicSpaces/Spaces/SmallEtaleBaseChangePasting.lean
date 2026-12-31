/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleBaseChangePasting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange

/-!
# The base change of a morphism of charts

## Main definitions

* `AlgebraicGeometry.Space.representablePullbackMap`: the base change along `f` of a morphism of
  étale charts of `Y`.

## Main results

* `AlgebraicGeometry.Space.representablePullbackMap_isPullback`: the square of the base change of a
  morphism of charts is cartesian.
* `AlgebraicGeometry.Space.representablePullbackMap_isPullback_site`: the square of
  `representablePullbackMap_isPullback` is cartesian in the site.
* `AlgebraicGeometry.Space.representablePullbackMap_isPullback_scheme`: the square of
  `representablePullbackMap_isPullback` is cartesian for the schemes.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom)

/-- The base change along `f` of a morphism of étale charts of `Y`. -/
abbrev representablePullbackMap {V W : SmallEtale B S hS Y.1} (k : V ⟶ W) :
    hf.pullback V.1.hom ⟶ hf.pullback W.1.hom :=
  hf.lift (hf.fst V.1.hom) (hf.snd V.1.hom ≫ k.hom.left)
    (representablePullback_lift_cond B S hS f hf k)

/-- The square of the base change of a morphism of charts is cartesian. -/
theorem representablePullbackMap_isPullback {V W : SmallEtale B S hS Y.1} (k : V ⟶ W) :
    IsPullback (yoneda.map (representablePullbackMap B S hS f hf k))
      (yoneda.map (hf.snd V.1.hom)) (yoneda.map (hf.snd W.1.hom))
      (yoneda.map k.hom.left) := by
  have hw : yoneda.map k.hom.left ≫ W.1.hom = V.1.hom := CostructuredArrow.w k.hom
  have hfstV : yoneda.map (representablePullbackMap B S hS f hf k) ≫
      hf.fst W.1.hom = hf.fst V.1.hom :=
    hf.lift_fst _ _ (representablePullback_lift_cond B S hS f hf k)
  have hsndV : representablePullbackMap B S hS f hf k ≫ hf.snd W.1.hom =
      hf.snd V.1.hom ≫ k.hom.left :=
    hf.lift_snd _ _ (representablePullback_lift_cond B S hS f hf k)
  have hsnd : yoneda.map (representablePullbackMap B S hS f hf k) ≫
      yoneda.map (hf.snd W.1.hom) =
      yoneda.map (hf.snd V.1.hom) ≫ yoneda.map k.hom.left := by
    rw [← yoneda.map_comp, ← yoneda.map_comp, hsndV]
  refine IsPullback.of_right (h₁₂ := hf.fst W.1.hom) ?_ hsnd (hf.isPullback W.1.hom)
  rw [hfstV, hw]
  exact hf.isPullback V.1.hom

/-- The square of `representablePullbackMap_isPullback` is cartesian in the site. -/
theorem representablePullbackMap_isPullback_site {V W : SmallEtale B S hS Y.1} (k : V ⟶ W) :
    IsPullback (representablePullbackMap B S hS f hf k) (hf.snd V.1.hom)
      (hf.snd W.1.hom) k.hom.left :=
  IsPullback.of_map_of_faithful yoneda (representablePullbackMap_isPullback B S hS f hf k)

/-- The square of `representablePullbackMap_isPullback` is cartesian for the schemes. -/
theorem representablePullbackMap_isPullback_scheme {V W : SmallEtale B S hS Y.1} (k : V ⟶ W) :
    IsPullback
      ((BigFppfOver.toScheme B S hS).map (representablePullbackMap B S hS f hf k))
      ((BigFppfOver.toScheme B S hS).map (hf.snd V.1.hom))
      ((BigFppfOver.toScheme B S hS).map (hf.snd W.1.hom))
      ((BigFppfOver.toScheme B S hS).map k.hom.left) :=
  (representablePullbackMap_isPullback_site B S hS f hf k).map (BigFppfOver.toScheme B S hS)

end AlgebraicGeometry.Space

end
