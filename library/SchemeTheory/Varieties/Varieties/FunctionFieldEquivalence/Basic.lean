/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Varieties/FunctionFieldEquivalence/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Properties

/-!
# Dominant morphisms and generic points

A dominant morphism of irreducible schemes maps the generic point to the generic point.

## Main results

* `AlgebraicGeometry.map_genericPoint_of_isDominant`: dominant morphisms preserve generic points.

## References

* [Stacks Project, Tag 0CC1](https://stacks.math.columbia.edu/tag/0CC1)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A dominant morphism of irreducible schemes maps the generic point to the generic point. -/
lemma map_genericPoint_of_isDominant {X Y : Scheme.{u}} [IrreducibleSpace X]
    [IrreducibleSpace Y] (f : X ⟶ Y) [IsDominant f] :
    f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_range] at h
  exact ((genericPoint_spec Y).eq h).symm

end AlgebraicGeometry
