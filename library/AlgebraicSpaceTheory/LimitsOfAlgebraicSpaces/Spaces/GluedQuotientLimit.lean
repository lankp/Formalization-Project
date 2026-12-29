/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GluedQuotientLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.GluedQuotientKernelPairLimit
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AffineLimitExistence
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.NoetherianApproximation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation

/-!
# The limit of the glued quotients is the space they approximate

Let `f : V ⟶ X` be an étale chart of an fppf sheaf `X` which is an isomorphism off an open
subspace `U ⊆ X` with inverse image `W ⊆ V` (an `AlgebraicGeometry.Space.ElementaryChart`), and
let `(V_i ⊇ W_i ⟶ U_i)` be a directed system of stages for it, with the extended relations
`R_i = V_i ⊔_{W_i} (W_i ×_{U_i} W_i)` and their quotients `X_i = V_i/R_i`
(`AlgebraicGeometry.Space.OpenKernelPairExtension.quotient`). Suppose the transition morphisms
of the `V_i` compose, are affine, and exhibit `V` as their limit. This file proves, in the order
of the proof of absolute Noetherian approximation, Stacks 07SU:

* the `X_i` form an inverse system,
  `AlgebraicGeometry.Space.ElementaryChart.LimitStageSystem.diagram`, and `V` maps to its limit `L`
  (step (a));
* the square formed by `V ⟶ L`, `V ⟶ V_{i₀}`, `L ⟶ X_{i₀}` and `V_{i₀} ⟶ X_{i₀}` is cartesian,
  so `V ⟶ L` is surjective and étale (step (b): the limit of a cartesian natural transformation
  is cartesian);
* the kernel pair of `V ⟶ L` is the kernel pair `R = V ×_X V` of `f` (step (c), from
  `AlgebraicGeometry.Space.ElementaryChart.StageMap.exists_lift_of_eq` and
  `AlgebraicGeometry.Space.ElementaryChart.StageSystem.eq_of_forall_exists_lift`), so that `X ≅ L`
  by the uniqueness of the target of a common presentation (Stacks 0262);
* hence `X` is the limit of the `X_i`, and has a Noetherian approximation as soon as the `X_i`
  are quasi-separated and of finite type over `Spec ℤ`.

Nothing here uses Stacks 07SF: the limit `L` is a limit of presheaves, which always exists, and
it is identified with `X` directly, so no size condition on the index set enters.

## References

* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
* [Stacks Project, Tag 0262](https://stacks.math.columbia.edu/tag/0262)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.Groupoids

universe v u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

local notation "F" => BigFppfOver.toScheme B S hS

end AlgebraicGeometry.Space

end
