/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/KernelPairOpenExtensionTransition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairOpenExtension

/-!
# Transition morphisms of extended kernel-pair relations

Let `E` and `E'` be two extended kernel-pair relations
(`AlgebraicGeometry.Space.OpenKernelPairExtension`): open immersions `W ⟶ V`, `W' ⟶ V'`,
morphisms `p : W ⟶ X`, `p' : W' ⟶ X'` with represented kernel pairs `Q`, `Q'`, and the glued
relations `R = V ⊔_W Q`, `R' = V' ⊔_{W'} Q'`. Given `v : V ⟶ V'`, `k : W ⟶ W'` and
`u : X ⟶ X'` such that `W` is the inverse image of `W'` in `V` and `W = W' ×_{X'} X`, the
relations are related by a morphism `r : R ⟶ R'` over `v`, and the squares formed by `r`, `v`
and either of the two morphisms `R ⟶ V`, `R' ⟶ V'` are cartesian.

This is the transition morphism of the relations `R_i` of the proof of absolute Noetherian
approximation, Stacks 07SU, with the cartesian square displayed there as Stacks 07SV.

## References

* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
* [Stacks Project, Tag 07SV](https://stacks.math.columbia.edu/tag/07SV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

local notation "F" => BigFppfOver.toScheme B S hS

end AlgebraicGeometry.Space

end
