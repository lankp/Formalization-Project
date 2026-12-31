/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteType/NoetherianSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.StacksAttribute

/-!
# Schemes finite over a locally Noetherian scheme

* `AlgebraicGeometry.isLocallyNoetherian_of_isFinite`: the source of a finite morphism to a locally
  Noetherian scheme is locally Noetherian.

## References

* [Stacks Project, Tag 01T6](https://stacks.math.columbia.edu/tag/01T6)
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

add_to_stacks 01T6 "locally Noetherian case: `f` locally of finite type, `S` locally Noetherian"
  AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian
add_to_ega "I 6.3.7" "more general" AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian
add_to_ega "II 7.4.1" "partial" AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian
add_to_ega "IV 1.3.3" AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian
add_to_ega "IV 1.3.5" "identity base change"
  AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian
add_to_ega "IV 4.7.3" "partial" AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian

/-- The source of a finite morphism with locally Noetherian target is locally Noetherian. -/
theorem isLocallyNoetherian_of_isFinite {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f]
    [IsLocallyNoetherian S] : IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian f

end AlgebraicGeometry

end
