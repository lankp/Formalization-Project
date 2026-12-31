/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/StalkTests.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Sites.Adjunction
public import Preliminaries.ModulesOnSites.Sheaf.KoszulExteriorBasis
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalkComplexIso
public import SchemeTheory.Divisors.Meromorphic.RegularIdealSheaves
public import SchemeTheory.Divisors.QuasiRegular

/-!
# The exterior algebra of a finite free sheaf

The tensor, exterior and symmetric algebras of the finite free sheaf `O ^ r` on a space.

## Main definitions

* `DCAG.RegularSequence.koszulAlgebras`

## References

* [Stacks Project, Tag 0639](https://stacks.math.columbia.edu/tag/0639)
* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
* [Stacks Project, Tag 063B](https://stacks.math.columbia.edu/tag/063B)
* [Stacks Project, Tag 063C](https://stacks.math.columbia.edu/tag/063C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.RegularSequence

section Koszul

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {r : ℕ}

/-- The tensor, exterior and symmetric algebras of the finite free sheaf `O ^ r`. -/
noncomputable def koszulAlgebras (Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u})
    (r : ℕ) :
    SheafOfModules.TensorExteriorSymmetricAlgebras.{u, u, u} (Opens.grothendieckTopology ↥X)
      (koszulFreeSheaf Osharp r) :=
  SheafOfModules.algebras.{u, u, u} _ _

end Koszul

end DCAG.RegularSequence

end
