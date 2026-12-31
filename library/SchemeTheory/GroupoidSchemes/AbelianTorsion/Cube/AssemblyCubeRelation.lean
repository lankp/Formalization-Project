/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/AbelianTorsion/Cube/AssemblyCubeRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.Assembly

/-!
# The cube relation for every invertible module on an abelian variety

Let `A` be an abelian variety over an algebraically closed field `k`. For every invertible
`𝒪_A`-module `L` there is an isomorphism

`m₁₂₃^*L ⊗ m₁^*L ⊗ m₂^*L ⊗ m₃^*L ≅ m₁₂^*L ⊗ m₁₃^*L ⊗ m₂₃^*L`

on `A × A × A` ([Stacks, Tag 0BFE](https://stacks.math.columbia.edu/tag/0BFE)).

## Main results

* `DCAG.Groupoids.hasCubeRelation_of_isAlgClosed`: `HasCubeRelation A` for every abelian
  variety over an algebraically closed field.

## References

* [Stacks Project, Tag 0BFE](https://stacks.math.columbia.edu/tag/0BFE)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open DCAG.SheafOfModules (schemeTensor picardClass pullbackPicardClass)
open scoped CategoryTheory.MonObj

universe u

namespace DCAG.Groupoids

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- The cube relation on an abelian variety over an algebraically closed field. The cube class
`D_L(f, g, t)` vanishes for every invertible `L` and all `f, g, t : B ⟶ A`. -/
theorem hasCubeRelation_of_isAlgClosed [IsAlgClosed k] [AlgebraicGeometry.IsAbelianVariety k A] :
    HasCubeRelation A :=
  fun L hL _ f g t ↦ cubeClass_eq_zero L hL f g t

end DCAG.Groupoids

end
