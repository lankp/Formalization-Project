/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/QuasicoherentFromSpaceBaseFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Groupoids.PulledBackModuleFunctor

/-!
# Faithfulness of the functor from the base to the groupoid

Let `(U, R, s, t, c)` be a groupoid in algebraic spaces, let `X` be an algebraic space and let
`φ : U ⟶ X` be an étale morphism with `t ≫ φ = s ≫ φ`.  The functor
`AlgebraicGeometry.Space.quasicoherentFromSpaceBase` sends a quasi-coherent `𝒪_X`-module `ℱ` to
`φ^*ℱ` with its canonical transition morphism.  A morphism of quasi-coherent modules on the
groupoid is a morphism of the underlying modules subject to a condition, and the underlying
morphism of the image of `ψ` is `φ^*ψ`, so the functor is faithful as soon as the inverse image
of modules along `φ` is.

## Main results

* `AlgebraicGeometry.Space.faithful_quasicoherentFromSpaceBase`: the functor is faithful as soon
  as `AlgebraicGeometry.Space.modulePullback` along `φ` is.

## References

* [Stacks Project, Tag 03M3](https://stacks.math.columbia.edu/tag/03M3)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {A : AlgebraicSpaces B S hS} (G : GroupoidInAlgebraicSpaces B S hS A)
  {X : AlgebraicSpaces B S hS}

/-- **The functor from the base to the groupoid is faithful as soon as the inverse image of
modules along `φ` is.** -/
theorem faithful_quasicoherentFromSpaceBase (φ : G.objects ⟶ X)
    (hφ : G.target ≫ φ = G.source ≫ φ)
    [(modulePullback B S hS φ).Faithful] :
    (quasicoherentFromSpaceBase B S hS G φ hφ).Faithful := by
  constructor
  intro M N g h hgh
  exact CategoryTheory.InducedCategory.hom_ext
    ((modulePullback B S hS φ).map_injective (congrArg QuasicoherentModule.Hom.hom hgh))

end AlgebraicGeometry.Space

end
