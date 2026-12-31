/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ResolutionProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.Tags.StacksAttribute

/-!
# The resolution property

## Main definitions

* `AlgebraicGeometry.HasResolutionProperty`: every quasi-coherent module of finite type on the
  scheme is a quotient of a finite locally free module.

## References

* [Stacks Project, Tag 0F86](https://stacks.math.columbia.edu/tag/0F86)
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- A scheme has the resolution property if every quasi-coherent module of finite type on it is a
quotient of a finite locally free module. -/
@[stacks 0F86]
class HasResolutionProperty (X : Scheme.{u}) : Prop where
  /-- Every quasi-coherent module of finite type is the target of an epimorphism from a finite
  locally free module. -/
  exists_finiteLocallyFree_quotient
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∃ (E : X.Modules)
      (_ : SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) E)
      (f : E ⟶ F), Epi f

end AlgebraicGeometry
