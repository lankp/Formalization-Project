/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/PureModules/EtaleBaseChange.lean and
StacksFrontier/AlgebraicGeometry/Flatness/PureModules/PurityCriterionLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Étale morphisms between base changes

A commutative square with étale morphisms `X' ⟶ X` and `S' ⟶ S` gives étale morphisms from
`X'` and its base changes to those of `X`.

## Main definitions

* `AlgebraicGeometry.etaleBaseChangeMap`, `AlgebraicGeometry.stalkBaseChangeMap`: the morphism
  `X' ×_{S'} T ⟶ X ×_S T`, and its case `T = Spec 𝒪_{S', s'}`.

## Main results

* `AlgebraicGeometry.etale_pullback_lift_of_etale`: the morphism `X' ⟶ X ×_S S'` is étale.
* `AlgebraicGeometry.etale_etaleBaseChangeMap`, `AlgebraicGeometry.etale_stalkBaseChangeMap`: the
  morphisms above are étale.

## References

* [Stacks Project, Tag 05H2](https://stacks.math.columbia.edu/tag/05H2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

variable {X' X S' S : Scheme.{u}}

/-- The morphism `X' ×_{S'} T ⟶ X ×_S T` induced by a commutative square and a morphism
`l : T ⟶ S'`. -/
noncomputable def etaleBaseChangeMap (f' : X' ⟶ S') (g' : X' ⟶ X)
    (g : S' ⟶ S) (f : X ⟶ S) (h : g' ≫ f = f' ≫ g) {T : Scheme.{u}} (l : T ⟶ S') :
    pullback f' l ⟶ pullback f (l ≫ g) :=
  pullback.map _ _ _ _ g' (𝟙 _) g h.symm (by simp)

/-- The morphism of `etaleBaseChangeMap` for `T = Spec 𝒪_{S', s'}`. -/
noncomputable def stalkBaseChangeMap (f' : X' ⟶ S') (g' : X' ⟶ X)
    (g : S' ⟶ S) (f : X ⟶ S) (h : g' ≫ f = f' ≫ g) (s' : S') :
    pullback f' (S'.fromSpecStalk s') ⟶ pullback f (S'.fromSpecStalk s' ≫ g) :=
  etaleBaseChangeMap f' g' g f h (S'.fromSpecStalk s')

/-- The morphism `X' ⟶ X ×_S B` induced by a commutative square with étale morphisms `X' ⟶ X` and
`B ⟶ S` is étale. -/
theorem etale_pullback_lift_of_etale {X S X' B : Scheme.{u}} (f : X ⟶ S) (pi : B ⟶ S)
    [Etale pi] (g : X' ⟶ X) [Etale g] (p : X' ⟶ B) (hsq : g ≫ f = p ≫ pi) :
    Etale (pullback.lift g p hsq) :=
  have : Etale (pullback.lift g p hsq ≫ pullback.fst f pi) := by
    rwa [pullback.lift_fst]
  Etale.of_comp _ (pullback.fst f pi)

/-- The morphism `X' ×_{S'} T ⟶ X ×_S T` induced by a commutative square with étale morphisms
`X' ⟶ X` and `S' ⟶ S` is étale. -/
theorem etale_etaleBaseChangeMap (f' : X' ⟶ S') (g' : X' ⟶ X)
    (g : S' ⟶ S) (f : X ⟶ S) (h : g' ≫ f = f' ≫ g) {T : Scheme.{u}} (l : T ⟶ S')
    [Etale g'] [Etale g] : Etale (etaleBaseChangeMap f' g' g f h l) := by
  have : etaleBaseChangeMap f' g' g f h l =
      pullback.map f' l (pullback.snd f g) l (pullback.lift g' f' h) (𝟙 _) (𝟙 _) (by simp)
        (by simp) ≫ (pullbackLeftPullbackSndIso f g l).hom := by
    ext <;> simp [etaleBaseChangeMap, pullback.map]
  have : MorphismProperty.IsStableUnderComposition @Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  rw [‹etaleBaseChangeMap f' g' g f h l = _›]
  exact MorphismProperty.comp_mem @Etale _ _
    (MorphismProperty.pullbackMap (etale_pullback_lift_of_etale f g g' f' h)
      (inferInstance : Etale (𝟙 _)) (by simp) (by simp)) inferInstance

/-- The morphism `X' ×_{S'} Spec 𝒪_{S', s'} ⟶ X ×_S Spec 𝒪_{S', s'}` induced by a commutative square
with étale morphisms `X' ⟶ X` and `S' ⟶ S` is étale. -/
@[stacks 05H2]
theorem etale_stalkBaseChangeMap (f' : X' ⟶ S') (g' : X' ⟶ X)
    (g : S' ⟶ S) (f : X ⟶ S) (h : g' ≫ f = f' ≫ g) (s' : S')
    [Etale g'] [Etale g] : Etale (stalkBaseChangeMap f' g' g f h s') :=
  etale_etaleBaseChangeMap f' g' g f h (S'.fromSpecStalk s')

end AlgebraicGeometry
