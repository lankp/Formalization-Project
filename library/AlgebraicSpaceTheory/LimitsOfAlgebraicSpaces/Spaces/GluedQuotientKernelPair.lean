/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GluedQuotientKernelPair.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.ElementaryChartKernelPair
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairOpenExtensionQuotient
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibresOpenCover

/-!
# The kernel pair of an elementary chart, read on the stages of an approximation

Let `f : V ⟶ X` be an étale chart which is an isomorphism off an open subspace `U ⊆ X`, with
inverse image `W ⊆ V` (an `AlgebraicGeometry.Space.ElementaryChart`). Suppose `V`, `W` and `U`
map to the stages `V_i`, `W_i`, `U_i` of an approximation, with `W_i ⊆ V_i` open and
`W_i ⟶ U_i` étale, compatibly, and let `R_i = V_i ⊔_{W_i} (W_i ×_{U_i} W_i)` be the extended
relations (`AlgebraicGeometry.Space.OpenKernelPairExtension`).

This file proves that two morphisms `a, b : Y ⟶ V` with the same image in `X` have images in
every `V_i` which are related by `R_i`: locally on `Y` they are either equal, and related by the
diagonal chart of `R_i`, or both factor through `W` with the same image in `U`, and are related by
the chart `W_i ×_{U_i} W_i` of `R_i`. This is the inclusion `V ×_X V ⊆ lim R_i` of the proof of
absolute Noetherian approximation, Stacks 07SU.

## References

* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

local notation "F" => BigFppfOver.toScheme B S hS

end AlgebraicGeometry.Space

end
