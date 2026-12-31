/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedCategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; universes; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.QuasiIsomorphism
public import Preliminaries.Tags.StacksAttribute

/-!
# The derived category of a differential graded algebra

The derived category `D(A, d)` of a differential graded algebra `(A, d)` is the localization of the
homotopy category of right differential graded `A`-modules at the quasi-isomorphisms. It is a
triangulated category.

## Main definitions

* `DifferentialGradedModule.derivedCategory`: the derived category.

## References

* [Stacks Project, Tag 09KX](https://stacks.math.columbia.edu/tag/09KX)
-/

@[expose] public section

universe u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]

/-- The derived category `D(A, d)` of right differential graded `A`-modules. -/
@[stacks 09KX "derived category"]
abbrev derivedCategory (A : DifferentialGradedAlgebra.{u, v} R) : Type (max u v (w + 1)) :=
  (quasiIsomorphisms.{u, v, w} A).Localization

end DifferentialGradedModule
