/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningInjectiveBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Base change of a morphism over a base

Let $X' → X$ be a morphism of schemes over $S$ and let $T → S$ be a morphism. The induced morphism
$X' ×_S T → X ×_S T$ is the base change of $X' → X$ along $X ×_S T → X$.

## Main definitions

* `AlgebraicGeometry.compBaseChangeMap`: the morphism $X' ×_S T → X ×_S T$

## Main results

* `AlgebraicGeometry.isPullback_baseChangeMap`: it is a base change of $X' → X$
* `AlgebraicGeometry.flat_baseChangeMap`: it is flat if $X' → X$ is flat
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The morphism `X' ×_S T ⟶ X ×_S T` induced by a morphism `g : X' ⟶ X` over `S`. -/
noncomputable def compBaseChangeMap {X' X S T : Scheme.{u}} (f : X ⟶ S) (g : X' ⟶ X) (h : T ⟶ S) :
    pullback (g ≫ f) h ⟶ pullback f h :=
  pullback.lift (pullback.fst (g ≫ f) h ≫ g) (pullback.snd (g ≫ f) h)
    (by rw [Category.assoc, pullback.condition])

/-- The morphism `X' ×_S T ⟶ X ×_S T` is the base change of `g` along the projection `X ×_S T ⟶ X`.
-/
theorem isPullback_baseChangeMap {X' X S T : Scheme.{u}} (f : X ⟶ S) (g : X' ⟶ X) (h : T ⟶ S) :
    IsPullback (compBaseChangeMap f g h) (pullback.fst (g ≫ f) h) (pullback.fst f h) g := by
  refine IsPullback.of_right (h₁₂ := pullback.snd f h) (h₂₂ := f) (v₁₃ := h) ?_
    (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f h).flip
  simpa only [compBaseChangeMap, pullback.lift_snd] using
    (IsPullback.of_hasPullback (g ≫ f) h).flip

/-- If `g : X' ⟶ X` is flat, then so is `X' ×_S T ⟶ X ×_S T`. -/
theorem flat_baseChangeMap {X' X S T : Scheme.{u}} (f : X ⟶ S) (g : X' ⟶ X) [Flat g]
    (h : T ⟶ S) : Flat (compBaseChangeMap f g h) :=
  MorphismProperty.of_isPullback (isPullback_baseChangeMap f g h).flip (inferInstance : Flat g)

end AlgebraicGeometry

end
