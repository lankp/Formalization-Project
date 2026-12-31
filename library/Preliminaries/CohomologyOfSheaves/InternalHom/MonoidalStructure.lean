/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/MonoidalStructure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Geometry.RingedSpace.Basic
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules

/-!
# Complexes of modules on a ringed space form a symmetric monoidal category

The tensor product of two complexes of modules on a ringed space is the total complex of the tensor
products of the terms, with the Koszul sign rule. The unit is the structure sheaf in degree zero.

## Main definitions

* `DCAG.Cohomology.MonoidalComplexes.symmetricMonoidalComplexes`: the symmetric monoidal structure.
* `DCAG.Cohomology.MonoidalComplexes.cochainComplexMonoidalCategory`: its monoidal structure.

## References

* [Stacks Project, Tag 0FP8](https://stacks.math.columbia.edu/tag/0FP8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry

noncomputable section

universe u

namespace DCAG.Cohomology.MonoidalComplexes

variable (X : RingedSpace.{u, u})

/-- The category of complexes of `O_X`-modules. It is reducible since it only abbreviates this
category. -/
abbrev Complexes := DCAG.Cohomology.MonoidalComplexesOfModules.Complexes X.sheaf

/-- The complexes of modules on a ringed space form a symmetric monoidal category with the total
tensor product and the structure sheaf in degree zero as unit. See also [EGA 0, 4.1.5]. -/
@[stacks 0FP8]
public def symmetricMonoidalComplexes :
    DCAG.Cohomology.MonoidalComplexesOfModules.SymmetricMonoidalComplexes X.sheaf :=
  DCAG.Cohomology.MonoidalComplexesOfModules.symmetricMonoidalComplexes X.sheaf

/-- The monoidal structure on complexes of modules on a ringed space. -/
@[instance_reducible]
public def cochainComplexMonoidalCategory : MonoidalCategory (Complexes X) :=
  (symmetricMonoidalComplexes X).monoidal

end DCAG.Cohomology.MonoidalComplexes

end

end
