/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/AbelianTorsion/Cube/AssemblyCubeRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.Assembly
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.OpenAtUnit
public import SchemeTheory.GroupoidSchemes.AbelianVariety.CubeRelationSiblings.ZPowPullback

/-!
# The cube relation for every invertible module on an abelian variety

Let `k` be an algebraically closed field, `A` an abelian variety over `k` and `L` an invertible
`𝒪_A`-module. The cube module of `L` on `A × A × A` is trivial: this is the assembly of
`Cube/Assembly.lean` (steps 2-4 of the cube proof) applied to the openness at the unit
`DCAG.Groupoids.trivialNearUnit` (`Cube/OpenAtUnit.lean`, step 1). This file records the
result as the property `DCAG.Groupoids.HasCubeRelation A` that the `_of_hasCubeRelation`
siblings of `CubeRelationSiblings/` consume, and as the isomorphism

`m₁₂₃^*L ⊗ m₁^*L ⊗ m₂^*L ⊗ m₃^*L ≅ m₁₂^*L ⊗ m₁₃^*L ⊗ m₂₃^*L`

of [Stacks, Tag 0BFE](https://stacks.math.columbia.edu/tag/0BFE), with nothing assumed.

## Main results

* `DCAG.Groupoids.hasCubeRelation_of_openAtUnit`: `HasCubeRelation A`, given the statement of
  step 1 of the cube proof.
* `DCAG.Groupoids.hasCubeRelation_of_isAlgClosed`: `HasCubeRelation A` for every abelian
  variety over an algebraically closed field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open DCAG.SheafOfModules (schemeTensor picardClass pullbackPicardClass)
open scoped CategoryTheory.MonObj

universe u

namespace DCAG.Groupoids

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

variable [IsAlgClosed k]

/-- **The cube relation for every invertible module on `A`**, given the openness of step 1. -/
theorem hasCubeRelation_of_openAtUnit [AlgebraicGeometry.IsAbelianVariety k A]
    (hopen : TrivialNearUnit A) : HasCubeRelation A :=
  fun L hL _ f g t => cubeClass_eq_zero_of_openAtUnit L hL hopen f g t

/-- **The cube relation for every invertible module on an abelian variety over an algebraically
closed field**: the cube class `D_L(f, g, t)` vanishes for every invertible `L` and every
`f, g, t : B ⟶ A`. Steps 2-4 (`hasCubeRelation_of_openAtUnit`) applied to step 1
(`trivialNearUnit`). -/
theorem hasCubeRelation_of_isAlgClosed [AlgebraicGeometry.IsAbelianVariety k A] :
    HasCubeRelation A :=
  hasCubeRelation_of_openAtUnit A (trivialNearUnit A)

end DCAG.Groupoids

end
