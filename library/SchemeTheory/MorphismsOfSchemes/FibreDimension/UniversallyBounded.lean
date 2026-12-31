/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/UniversallyBounded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank

/-!
# Universally bounded fibres

An integer `n` bounds the degrees of the fibres of a morphism of schemes if every fibre is finite
locally free over the residue field of degree at most `n`. The fibres are *universally bounded* if
there is such an `n`.

## Main definitions

* `AlgebraicGeometry.BoundsFiberDegrees`: an integer bounds the degrees of the fibres.
* `AlgebraicGeometry.HasUniversallyBoundedFibers`: the fibres are universally bounded.

## References

* [Stacks Project, Tag 03J4](https://stacks.math.columbia.edu/tag/03J4)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Stacks 03J4, (1).** The integer `n` *bounds the degrees of the fibres* of `f` if every fibre
is finite locally free over the residue field of a rank at most `n`. -/
@[stacks 03J4 "part (1)"]
public abbrev BoundsFiberDegrees {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℤ) : Prop :=
  ∀ y : Y, ∃ r : ℕ, (r : ℤ) ≤ n ∧
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank (f.fiberToSpecResidueField y) r

/-- **Stacks 03J4, (2).** The fibres of `f` are *universally bounded* if an integer bounds their
degrees. -/
@[stacks 03J4 "part (2)"]
public abbrev HasUniversallyBoundedFibers {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∃ n : ℤ, BoundsFiberDegrees f n

end AlgebraicGeometry

end
