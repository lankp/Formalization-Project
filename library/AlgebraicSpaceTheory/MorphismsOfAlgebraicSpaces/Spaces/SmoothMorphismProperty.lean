/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmoothMorphismProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition

/-!
# Smooth morphisms as a morphism property

## Main definitions

* `AlgebraicGeometry.Space.smoothMorphismProperty`: smoothness, as a property of morphisms of
  algebraic spaces.

## Main results

* `AlgebraicGeometry.Space.isSmooth_comp`: **Stacks 03ZD**, the composite of smooth morphisms is
  smooth.
* `AlgebraicGeometry.Space.instIsStableUnderCompositionSmoothMorphismProperty`,
  `AlgebraicGeometry.Space.instIsStableUnderBaseChangeSmoothMorphismProperty`: smoothness is stable
  under composition and base change.

## References

* [Stacks Project, Tag 03ZC](https://stacks.math.columbia.edu/tag/03ZC)
* [Stacks Project, Tag 03ZD](https://stacks.math.columbia.edu/tag/03ZD)
* [Stacks Project, Tag 03ZE](https://stacks.math.columbia.edu/tag/03ZE)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Smoothness as a property of morphisms of algebraic spaces over `S`. -/
abbrev smoothMorphismProperty : MorphismProperty (AlgebraicSpaces B S hS) :=
  fun _ _ f ↦ IsSmooth B S hS f.hom

/-- **Stacks 03ZE.** Smoothness is stable under base change. -/
instance instIsStableUnderBaseChangeSmoothMorphismProperty :
    (smoothMorphismProperty B S hS).IsStableUnderBaseChange :=
  isSmooth_isStableUnderBaseChange B S hS

/-- **Stacks 03ZD.** The composite of two smooth morphisms of algebraic spaces is smooth. -/
@[stacks 03ZD]
theorem isSmooth_comp {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsSmooth B S hS f) (hg : IsSmooth B S hS g) :
    IsSmooth B S hS (f ≫ g) :=
  holdsOnEveryEtaleChart_comp B S hS
    (@AlgebraicGeometry.Smooth.{u} : MorphismProperty Scheme.{u})
    Smooth.isEtaleLocalOnSourceAndTarget hX hY hZ f g hf hg

/-- **Stacks 03ZD.** Smoothness is stable under composition. -/
instance instIsStableUnderCompositionSmoothMorphismProperty :
    (smoothMorphismProperty B S hS).IsStableUnderComposition :=
  holdsOnEveryEtaleChart_isStableUnderComposition B S hS
    (@AlgebraicGeometry.Smooth.{u} : MorphismProperty Scheme.{u})
    Smooth.isEtaleLocalOnSourceAndTarget

end AlgebraicGeometry.Space

end
