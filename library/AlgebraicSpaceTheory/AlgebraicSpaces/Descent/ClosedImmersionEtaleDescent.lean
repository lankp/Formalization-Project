/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ClosedImmersionEtaleDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineSourceEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.ClosedImmersionLocalCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.OpenImmersionEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import SchemeTheory.Descent.AffineHomDescentCocycle

/-!
# Closed immersions of algebraic spaces along a surjective étale chart

`AlgebraicGeometry.Space.IsEffectiveDescentAlongSurjectiveEtale B S hS P` is the one geometric
hypothesis of Stacks 03I2. At `P = AlgebraicGeometry.IsClosedImmersion` it holds outright, as
`AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_isClosedImmersion` of
`AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ClosedImmersionEffectiveDescent`, and this file draws
the consequence: Stacks 03I2 itself for closed immersions.

It also records the two facts about the big fppf site that a subobject of an object of the site
needs: the source of a monomorphism into an object of the site is again an object of the site,
and a property of morphisms of schemes which respects isomorphisms transfers between a morphism
of affine schemes and the induced morphism of spectra of global sections.

## Main results

* `AlgebraicGeometry.Space.isAlgebraicSpace_and_isClosedImmersion_of_surjectiveEtaleChart` is
  Stacks 03I2 itself for closed immersions, unconditionally.

## Implementation notes

*Why no cardinal hypothesis appears.* The object descended by
`AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_isClosedImmersion` is the source
of a monomorphism into an object of the site, and
`AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit` bounds its size by the cutoff for
*any* monomorphism, since the cutoff is closed under powersets. Nothing has to be said about its
cofinality.

## References

* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace Space

/-- **Stacks 03I2 for closed immersions**, unconditionally. Let `f : X ⟶ Y` be a morphism of
presheaves on the big fppf site of `S` with `X` a sheaf and `Y` an algebraic space over `S`. If
some surjective étale chart `g` of `Y` makes the base change of `f` a closed immersion, then `X`
is an algebraic space over `S` and `f` is a closed immersion.

This is
`AlgebraicGeometry.Space.isAlgebraicSpace_and_presheaf_of_surjectiveEtaleChart_of_descent`
with its descent hypothesis supplied by
`AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_isClosedImmersion`. -/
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

end
