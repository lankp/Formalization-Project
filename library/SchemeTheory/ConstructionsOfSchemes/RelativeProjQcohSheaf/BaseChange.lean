/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Basic

/-!
# Base change of a graded algebra

For a morphism `g : S' ⟶ S` and a graded `𝒪_S`-algebra `𝒜`, the pullback `g^*𝒜` is a graded
`𝒪_{S'}`-algebra.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.baseAlgebra`: the algebra `g^*𝒜`.

## References

* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S S' T : Scheme.{u}}

/-- The graded algebra `g^*𝒜`, with pieces `g^*𝒜_n`. -/
def baseAlgebra (g : S' ⟶ S)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) :
    SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S'.toRingedSpace) :=
  DCAG.RingedSpace.pullbackGradedAlgebra (ringedSpaceHom g) A

/-- The piece of degree `n` of `g^*𝒜` is `g^*𝒜_n`. -/
@[simp] theorem baseAlgebra_piece (g : S' ⟶ S)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (n : ℤ) :
    (baseAlgebra g A).piece n = (pullbackFunctor (ringedSpaceHom g)).obj (A.piece n) :=
  rfl

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
