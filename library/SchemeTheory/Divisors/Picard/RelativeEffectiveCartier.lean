/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/RelativeEffectiveCartier.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.Divisors.EffectiveCartier

/-!
# Relative effective Cartier divisors

Let `f : X ⟶ S` be a morphism of schemes. A closed subscheme `D ⊆ X` is a *relative effective
Cartier divisor* over `S` when it is an effective Cartier divisor on `X` and `D ⟶ S` is flat.

## Main definitions

* `DCAG.Divisors.IsRelativeEffectiveCartierDivisor`: a closed subscheme of `X` is a *relative
  effective Cartier divisor* over `S` when it is an effective Cartier divisor on `X` and its
  structure morphism to `S` is flat

## References

* [Stacks Project, Tag 062T](https://stacks.math.columbia.edu/tag/062T)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Divisors

/-- A closed subscheme of `X` is a *relative effective Cartier divisor* over `S` when it is an
effective Cartier divisor on `X` and its structure morphism to `S` is flat ([Stacks, Tag 062T]). -/
@[stacks 062T]
abbrev IsRelativeEffectiveCartierDivisor {X S : Scheme.{u}}
    (f : X ⟶ S) (I : X.IdealSheafData) : Prop :=
  IsEffectiveCartierDivisor I ∧ Flat (I.subschemeι ≫ f)

end DCAG.Divisors

end
