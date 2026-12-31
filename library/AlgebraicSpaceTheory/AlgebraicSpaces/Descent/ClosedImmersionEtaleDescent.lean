/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ClosedImmersionEtaleDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ClosedImmersionEffectiveDescent

/-!
# Closed immersions of algebraic spaces are étale local on the target

## Main results

* `AlgebraicGeometry.Space.isAlgebraicSpace_and_isClosedImmersion_of_surjectiveEtaleChart`

## References

* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace Space

/-- Let `f : X ⟶ Y` be a morphism from a sheaf to an algebraic space over `S`.  If its base change
along a surjective étale morphism `h_U ⟶ Y` is a closed immersion, then `X` is an algebraic space
and `f` is a closed immersion.  See [Stacks, Tag 03I2]. -/
theorem isAlgebraicSpace_and_isClosedImmersion_of_surjectiveEtaleChart
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hY : IsAlgebraicSpace B S hS Y)
    {U : BigFppfOver B S hS} {g : yoneda.obj U ⟶ Y}
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (hV : IsClosedImmersion B S hS (pullback.snd f g)) :
    IsAlgebraicSpace B S hS X ∧ IsClosedImmersion B S hS f :=
  have : MorphismProperty.RespectsIso (@_root_.AlgebraicGeometry.IsClosedImmersion.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  isAlgebraicSpace_and_presheaf_of_surjectiveEtaleChart_of_descent
    (isEffectiveDescentAlongSurjectiveEtale_isClosedImmersion B S hS) hX hY hs he hV

end Space

end AlgebraicGeometry
