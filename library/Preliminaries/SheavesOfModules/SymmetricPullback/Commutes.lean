/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricPullback/Commutes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra

/-!
# The generators of the inverse image of a graded algebra

## References

* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace PresheafOfModules Opposite
open scoped TensorProduct
universe u

namespace DCAG.RingedSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace RingedSpaceModuleAdjunction

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y))
  {F : SheafOfModules.{u} (structureRingSheaf Y)}

/-- The morphism `f^* F ⟶ (f^* A)₁` that a morphism `F ⟶ A₁` into the part of degree one of a sheaf
of graded algebras induces. -/
noncomputable abbrev pullbackGen (ι : F ⟶ A.piece 1) :
    (pullbackFunctor f).obj F ⟶ (pullbackGradedAlgebra f A).piece 1 :=
  (pullbackFunctor f).map ι

end DCAG.RingedSpace

end
