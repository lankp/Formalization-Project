/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpec/FunctorOfPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Representability
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecRepresentability.Basic

/-!
# The functor of points of a relative spectrum

Let `X` be a scheme and let `A` be a quasi-coherent sheaf of commutative `𝒪_X`-algebras. The
relative spectrum of `A` is described by the contravariant functor sending a test scheme `T` to
the set of pairs `(f, φ)` consisting of a morphism of schemes `f : T ⟶ X` and a morphism
`φ : A ⟶ f_* 𝒪_T` of sheaves of `𝒪_X`-algebras, a morphism of test schemes acting by pullback
of such pairs.

This file records how that functor behaves and gives the criterion by which a scheme over the
base is recognised as representing it. It then proves the two general facts about the functor
on which the representability argument of [Stacks, Tag 01LU] rests, neither of which mentions
base change of a quasi-coherent algebra: the functor is a sheaf for the Zariski topology on
schemes, and a Zariski sheaf over the functor of points of a scheme is representable as soon as
its base change to each member of an open cover of that scheme is.

## Implementation notes

A morphism `φ : A ⟶ f_* 𝒪_T` of sheaves of `𝒪_X`-algebras is recorded as a morphism in the
category of presheaves of commutative rings under `𝒪_X`, from the structure morphism of `A` to
the comorphism of `f`. This loses nothing: a morphism of sheaves is a morphism of the
underlying presheaves, and for commutative rings an algebra map is exactly a ring map
commuting with the two structure morphisms.

The source of the Stacks tag describes `φ` instead as a morphism of `𝒪_T`-algebras
`f^*A ⟶ 𝒪_T`, and notes that the two descriptions, together with the description by
`f^{-1}𝒪_S`-algebra maps `f^{-1}A ⟶ 𝒪_T`, carry the same data.

The sheaf property is proved by gluing on the level of presheafed spaces. A relative-spectrum
pair `(f, φ)` over `T` is the same thing as a morphism of presheafed spaces from `T` to the
pair `(S, A)` whose composite with the structural map of `(S, A)` is `f`. Morphisms of
presheafed spaces glue along an open cover of a scheme because the forgetful functor from
schemes to presheafed spaces preserves the relevant pullbacks and carries the glued cover to a
colimit.

Local representability is `AlgebraicGeometry.Scheme.LocalRepresentability.isRepresentable`
applied to the coproduct of the representing objects of the base changes. The content of the
argument is that the induced map out of that coproduct is locally surjective, which is checked
on the pullback cover of a test scheme.

Together with representability over an affine base
(`DCAG.RelativeSpec.relativeSpecFunctor_representableBy`, Tag 01LT) and the base-change
description of Tag 01LS, the two results of the second half give one proof of Tag 01LU. This
library proves Tag 01LU instead by gluing the affine spectra directly; that is
`DCAG.RelativeSpec.relativeSpecFunctor_isRepresentable`.

Every rewrite the geometric arguments need has to match through the bundled projections of a
`Scheme.Cover` (its index type) and of `PresheafedSpace` (the image of the forgetful functor
against `Scheme.toPresheafedSpace`), and the resulting goals are not type-correct at
`implicit` transparency, so the rewrites fail. The `Abstract` section below therefore restates
each of those steps as a lemma about an arbitrary category or functor, in which the composites
appear as named hypotheses; the geometric proofs apply them as terms and the identifications
are then discharged during elaboration.

## References

* [Stacks Project, Tag 01LR](https://stacks.math.columbia.edu/tag/01LR)
* [Stacks Project, Tag 01LU](https://stacks.math.columbia.edu/tag/01LU)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u v

namespace DCAG.RelativeSpecFunctorOfPoints

open CategoryTheory.Limits

/-! ### Abstract categorical helpers

Every lemma in this section is stated for an arbitrary category or functor. They are the
reformulations that let the geometric arguments below be written as terms: a `rw` inside the
geometric goals has to match through the bundled projections of a `Scheme.Cover` and of
`PresheafedSpace`, which is not type-correct at `implicit` transparency, whereas naming the
composites as hypotheses of an abstract lemma discharges the same identifications during
elaboration.
-/

section Abstract

variable {C : Type*} [Category C]

/-- Cancel an isomorphism on the right of a known factorisation. -/
theorem comp_inv_eq_of_comp_eq {X Y Z : C} {a : X ⟶ Y} {h : Y ⟶ Z} [IsIso h] {b : X ⟶ Z}
    (w : a ≫ h = b) : b ≫ inv h = a := by
  rw [← w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end Abstract

end DCAG.RelativeSpecFunctorOfPoints

end
