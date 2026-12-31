/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Algebraic spaces over a scheme

An *algebraic space* over a scheme `S` of a big fppf site `B` is a sheaf of sets on the big fppf
site of `S` that has representable diagonal and admits a surjective étale morphism from a
representable presheaf.

## Main definitions

* `AlgebraicGeometry.IsAlgebraicSpace`: a presheaf on the big fppf site of `S` is an algebraic space
  over `S`.

## Implementation notes

A property of a representable morphism of presheaves is stated with
`CategoryTheory.MorphismProperty.presheaf`: the morphism is representable, and each represented base
change of it has the property.

## References

* [Stacks Project, Tag 025Y](https://stacks.math.columbia.edu/tag/025Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Being affine is Zariski-local at the target, for morphisms of schemes. -/
theorem isZariskiLocalAtTarget_isAffineHom :
    IsZariskiLocalAtTarget (@IsAffineHom.{u} : MorphismProperty Scheme.{u}) :=
  @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine

/-- Étale morphisms of schemes are stable under composition.  See also [SGA, 1 I 4.6]. -/
instance etale_isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition (@Etale.{u}) :=
  (inferInstance : MorphismProperty.IsMultiplicative (@Etale.{u})).toIsStableUnderComposition

/-- Surjective morphisms of schemes are stable under composition.  See also [EGA, I 2.2.7]. -/
instance instIsStableUnderCompositionSurjective :
    MorphismProperty.IsStableUnderComposition (@Surjective.{u}) :=
  (inferInstance : MorphismProperty.IsMultiplicative (@Surjective.{u})).toIsStableUnderComposition

/-- Étale morphisms of schemes are invariant under isomorphisms. -/
instance etale_respectsIso :
    MorphismProperty.RespectsIso (@Etale.{u} : MorphismProperty Scheme.{u}) :=
  MorphismProperty.IsStableUnderBaseChange.respectsIso

/-- **Stacks 025Y.** A presheaf of sets on the big fppf site of `S` is an *algebraic space* over
`S` if it is an fppf sheaf, has representable diagonal, and admits a surjective étale morphism from
a representable presheaf. -/
@[stacks 025Y]
structure IsAlgebraicSpace (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop where
  /-- The fppf sheaf condition. -/
  isSheaf : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F
  /-- Representability of the diagonal. -/
  diagonal_representable : yoneda.relativelyRepresentable (diag F)
  /-- A scheme atlas, surjective and étale after every representable base change. -/
  exists_atlas : ∃ (U : BigFppfOver B S hS) (f : yoneda.obj U ⟶ F),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) f ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) f

end AlgebraicGeometry
