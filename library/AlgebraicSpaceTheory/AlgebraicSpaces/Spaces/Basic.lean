/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Algebraic spaces over a scheme

An *algebraic space* over a scheme `S` contained in a big fppf site `B` is a presheaf of
sets on the big fppf site of `S` which is a sheaf, has representable diagonal, and admits a
surjective étale morphism from a representable presheaf.

The scheme over the base is an object of the slice site
`AlgebraicGeometry.BigFppfOver B S hS`, so `S`-schemes and the size cutoff of `B` are both
recorded in the ambient category rather than in the predicate. Representability of the
diagonal and of the atlas is relative to the Yoneda embedding of that slice, in the sense
of `CategoryTheory.Functor.relativelyRepresentable`. Surjectivity and étaleness of the
atlas are expressed with `CategoryTheory.MorphismProperty.presheaf`, which tests the
property after every representable base change; the properties so tested are the inverse
images along `AlgebraicGeometry.BigFppfOver.toScheme` of Mathlib's
`AlgebraicGeometry.Surjective` and `AlgebraicGeometry.Etale`. Consequently a user may apply
the `exists_atlas` field either to the atlas itself or to any of its represented pullbacks.

## Main definitions

* `AlgebraicGeometry.IsAlgebraicSpace` is the property of a presheaf on the big fppf site
  of `S` that it is an algebraic space over `S`.

## Main results

There are no propositional results. The projections of
`AlgebraicGeometry.IsAlgebraicSpace` give its sheaf condition, its representable diagonal,
and its surjective étale scheme atlas.

## References

* [Stacks Project, Tag 025Y](https://stacks.math.columbia.edu/tag/025Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Being an affine morphism of schemes is Zariski-local at the target.  Mathlib proves the
affine-property version and derives this from it, but instance search cannot connect the two
without being told which affine property to use. -/
@[sga "3 XIX 5.13" "Reduction step"]
public theorem isZariskiLocalAtTarget_isAffineHom :
    IsZariskiLocalAtTarget (@IsAffineHom.{u} : MorphismProperty Scheme.{u}) :=
  @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine

/-- Étale morphisms of schemes are stable under composition.  Mathlib proves the stronger
`MorphismProperty.IsMultiplicative` for them but does not expose this half as an instance. -/
@[sga "1 I 4.6"]
public instance etale_isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition (@Etale.{u}) :=
  (inferInstance : MorphismProperty.IsMultiplicative (@Etale.{u})).toIsStableUnderComposition

/-- Étale morphisms of schemes are invariant under isomorphism, by Mathlib's stability under
base change. -/
public instance etale_respectsIso :
    MorphismProperty.RespectsIso (@Etale.{u} : MorphismProperty Scheme.{u}) :=
  MorphismProperty.IsStableUnderBaseChange.respectsIso

/-- **Stacks 025Y.** A presheaf of sets on the big fppf site of `S` is an *algebraic space*
over `S` when it is an fppf sheaf, has representable diagonal, and admits a surjective
étale morphism from a representable presheaf. -/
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

end
