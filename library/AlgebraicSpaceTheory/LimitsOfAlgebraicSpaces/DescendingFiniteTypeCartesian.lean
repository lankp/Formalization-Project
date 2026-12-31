/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/DescendingFiniteTypeCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.DecentOpenSubspace
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphismProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FlatImageSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.RelativeLimitApproximation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageFlatBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticDensity.Density
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper

/-!
# Closed immersions that factor through a monomorphism

Let `f ≫ g` be a closed immersion of presheaves over `S` with `g` a monomorphism. Then `f` is a
closed immersion. In the descent of a cartesian square to a stage of a limit it applies to the
morphism from the image system to the fibre product.

## Main results

* `AlgebraicGeometry.Space.isClosedImmersion_of_comp_mono`: a morphism whose composite with a
  monomorphism is a closed immersion is a closed immersion: it is the base change of the composite
  along the monomorphism.

## References

* [Stacks Project, Tag 0CPF](https://stacks.math.columbia.edu/tag/0CPF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-- A morphism whose composite with a monomorphism is a closed immersion is a closed immersion. -/
theorem isClosedImmersion_of_comp_mono (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Mono g] (hfg : IsClosedImmersion B S hS (f ≫ g)) : IsClosedImmersion B S hS f :=
  (isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 X) (snd := f) (f := f ≫ g) (g := g)
      ⟨Category.id_comp _⟩) hfg

end AlgebraicGeometry.Space
