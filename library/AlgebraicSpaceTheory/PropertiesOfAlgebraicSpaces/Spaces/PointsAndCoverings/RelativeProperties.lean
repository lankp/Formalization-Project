/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsAndCoverings/RelativeProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Properties of morphisms on the big fppf site over a scheme

## Main results

* `CategoryTheory.MorphismProperty.inverseImage_isStableUnderBaseChange`: the inverse image of a
  property that is stable under base change, along a functor that preserves fibre products.
* `AlgebraicGeometry.Space.preservesLimitsOfShape_walkingCospan_toScheme`: the functor from the big
  fppf site over `S` to schemes preserves fibre products.
* `AlgebraicGeometry.surjective_isStableUnderComposition`: surjective morphisms of schemes are
  stable under composition.
* `AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff`: for a property `P` of
  morphisms of schemes that is stable under base change, `yoneda.map j` has `P` in the relative
  sense if and only if `j` has `P`.

## References

* [Stacks Project, Tag 021S](https://stacks.math.columbia.edu/tag/021S)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.MorphismProperty

/-- The inverse image of a property that is stable under base change, along a functor that preserves
fibre products, is stable under base change. -/
theorem inverseImage_isStableUnderBaseChange {C : Type v} {D : Type w}
    [Category C] [Category D] (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F]
    (P : MorphismProperty D) [P.IsStableUnderBaseChange] :
    (P.inverseImage F).IsStableUnderBaseChange where
  of_isPullback sq hg := IsStableUnderBaseChange.of_isPullback (P := P) (sq.map F) hg

end CategoryTheory.MorphismProperty

namespace AlgebraicGeometry

/-- Surjective morphisms of schemes are stable under composition [EGA, I 2.2.7]. -/
@[ega "I 2.2.7"]
theorem surjective_isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition
      (@Surjective.{u} : MorphismProperty Scheme.{u}) :=
  MorphismProperty.IsMultiplicative.toIsStableUnderComposition

namespace Space

/-- The functor from the big fppf site over `S` to schemes preserves fibre products. -/
theorem preservesLimitsOfShape_walkingCospan_toScheme (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) :
    PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
  comp_preservesLimitsOfShape _ _

end Space

/-- Let `P` be a property of morphisms of schemes that is stable under base change. The morphism of
presheaves `yoneda.map j` has `P` in the relative sense if and only if `j` has `P`. -/
theorem BigFppfOver.presheaf_inverseImage_yoneda_map_iff
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    {W U : BigFppfOver B S hS} (j : W ⟶ U) :
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map j) ↔
      P ((BigFppfOver.toScheme B S hS).map j) := by
  have := MorphismProperty.inverseImage_isStableUnderBaseChange (BigFppfOver.toScheme B S hS) P
  exact MorphismProperty.relative_map_iff

end AlgebraicGeometry

end
