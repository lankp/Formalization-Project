/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteType/LocallyNoetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Preliminaries.Tags.StacksAttribute

/-!
# Morphisms locally of finite type to a locally Noetherian scheme

* `AlgebraicGeometry.quasiSeparated_of_locallyOfFiniteType`: a morphism locally of finite type to a
  locally Noetherian scheme is quasi-separated.

## References

* [Stacks Project, Tag 01T7](https://stacks.math.columbia.edu/tag/01T7)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory

universe u

/-- A morphism locally of finite type over a locally Noetherian scheme is quasi-separated. -/
@[stacks 01T7]
instance quasiSeparated_of_locallyOfFiniteType {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [IsLocallyNoetherian S] : QuasiSeparated f := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  infer_instance

end AlgebraicGeometry
