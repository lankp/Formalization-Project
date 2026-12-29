/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricPullback/Commutes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.SymmetricPullback.BilinearExt
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge

/-!
# The pulled-back degree-one generator of a symmetric algebra pairwise commutes

Let `f : X ⟶ Y` be a morphism of ringed spaces, `A` a sheaf of graded `𝒪_Y`-algebras and
`ι : F ⟶ A.piece 1` a degree-one generator. `DCAG.RingedSpace.pullbackGradedAlgebra` makes
`f^*A` a sheaf of graded `𝒪_X`-algebras, and `(f^*ι)` is a degree-one generator of it. This
file proves the side condition that the universal property of the *symmetric* algebra attaches
to a generator — `SheafOfModules.GradedAlgebra.PairwiseCommutes` — transfers along `f^*`, and
along the pushforward.

## References

* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace PresheafOfModules Opposite
open scoped TensorProduct
universe u

namespace DCAG.RingedSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace RingedSpaceModuleAdjunction
  SheafOfModules.GradedAlgebra

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y))
  {F : SheafOfModules.{u} (structureRingSheaf Y)}

/-- The degree-one generator of the pulled-back graded algebra obtained from a degree-one
generator of `A`: the pullback of `ι`, whose target is the degree-one piece of
`DCAG.RingedSpace.pullbackGradedAlgebra` on the nose. -/
noncomputable abbrev pullbackGen (ι : F ⟶ A.piece 1) :
    (pullbackFunctor f).obj F ⟶ (pullbackGradedAlgebra f A).piece 1 :=
  (pullbackFunctor f).map ι

end DCAG.RingedSpace

end
