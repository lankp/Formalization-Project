/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms

/-!
# Morphisms of finite presentation of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.IsLocallyOfFinitePresentation`: morphisms locally of finite presentation.
* `AlgebraicGeometry.Space.IsFinitePresentation`: morphisms of finite presentation. They are
  quasi-separated by definition.

## References

* [Stacks Project, Tag 03XP](https://stacks.math.columbia.edu/tag/03XP)
* [Stacks Project, Tag 04RD](https://stacks.math.columbia.edu/tag/04RD)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03XP, part (1).** A morphism of algebraic spaces over `S` is locally of finite
presentation if the morphism of schemes of every commutative square of étale charts is. -/
@[stacks 03XP "part (1)"]
abbrev IsLocallyOfFinitePresentation (f : X ⟶ Y) : Prop :=
  HoldsOnEveryEtaleChart B S hS
    (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u}) f

/-- **Stacks 03XP, part (3).** A morphism of algebraic spaces over `S` is of finite presentation if
it is locally of finite presentation, quasi-compact and quasi-separated. -/
@[stacks 03XP "part (3)"]
abbrev IsFinitePresentation (f : X ⟶ Y) : Prop :=
  IsLocallyOfFinitePresentation B S hS f ∧
    IsQuasiCompact B S hS f ∧ IsQuasiSeparated B S hS f

/- **Stacks 04RD.** Morphisms of algebraic spaces with a property of morphisms of schemes that is
étale local on source and target. -/
add_to_stacks 04RD AlgebraicGeometry.Space.HoldsOnEveryEtaleChart

end AlgebraicGeometry.Space

end
