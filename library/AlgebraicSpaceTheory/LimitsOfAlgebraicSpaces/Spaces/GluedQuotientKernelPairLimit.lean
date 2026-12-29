/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GluedQuotientKernelPairLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.GluedQuotientKernelPair
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Morphisms related by every stage relation have the same image in `X`

This is the converse of `AlgebraicGeometry.Space.ElementaryChart.StageMap.exists_lift_of_eq`:
let an elementary chart `f : V ⟶ X` with open part `U ⊆ X` and inverse image `W ⊆ V` map
compatibly to the stages `E_i` of a directed system of extended relations
(`AlgebraicGeometry.Space.OpenKernelPairExtension`), with transition morphisms
(`AlgebraicGeometry.Space.OpenKernelPairExtension.Transition`), in such a way that `W` is the
inverse image of every `W_i`, and that morphisms into `V` and into `U` are determined by their
images in the stages beyond any given one. Then two morphisms `a, b : Y ⟶ V` whose images in
every stage are related by the relation `R_i` have the same image in `X`.

This is the inclusion `lim R_i ⊆ V ×_X V` of the proof of absolute Noetherian approximation,
Stacks 07SU: "`R` is the union of `W ×_U W` and `V` glued along `W`".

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
