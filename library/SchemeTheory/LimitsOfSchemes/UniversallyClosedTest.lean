/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/UniversallyClosedTest.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.General.Basic

/-!
# Testing universal closedness on finitely presented base changes (Stacks 05JX)

For a quasi-compact morphism of schemes `f : X ⟶ S` the following are equivalent: `f` is universally
closed; every base change of `f` along a morphism locally of finite presentation is a closed map;
and the base change of `f` to affine `n`-space over `S` is a closed map for every natural number
`n`.

## Main results

* `AlgebraicGeometry.universallyClosed_tfae`: a quasi-compact morphism is universally closed if and
  only if its base changes to all affine spaces are closed ([Stacks, Tag 05JX]).

## References

* [Stacks Project, Tag 05JX](https://stacks.math.columbia.edu/tag/05JX)
-/

public section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.AffineLimitApproximation

universe u

namespace AlgebraicGeometry

/-- A quasi-compact morphism is universally closed if and only if all its base changes along
morphisms locally of finite presentation are closed, and if and only if its base changes to all
affine spaces are closed. -/
@[stacks 05JX]
theorem universallyClosed_tfae {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] :
    List.TFAE
      [UniversallyClosed f,
       ∀ (S' : Scheme.{u}) (g : S' ⟶ S),
         LocallyOfFinitePresentation g → IsClosedMap (pullback.snd f g),
       ∀ n : ℕ, IsClosedMap (AffineSpace.map (ULift.{u} (Fin n)) f)] := by
  tfae_have 1 → 3 := fun hf n ↦
    hf.universally_isClosedMap _ _ _ (AffineSpace.isPullback_map f)
  tfae_have 3 → 2 := fun h S' g _ ↦
    isClosedMap_pullbackSnd_of_forall_isClosedMap_affineSpaceMap f h S' g
  tfae_have 2 → 1 := fun h ↦
    universallyClosed_of_forall_isClosedMap_pullbackSnd f h
  tfae_finish

end AlgebraicGeometry

end
