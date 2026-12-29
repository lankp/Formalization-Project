/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModuleGlobalSectionsFork.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleDirectImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleGlobalSectionsFork

/-!
# Global sections of a module on the small étale site as an equalizer over a chart

`AlgebraicGeometry.Space.sectionsComparisonEquivEqualizer` reads the equalizer presentation of
Stacks 03M8 on the sections of a sheaf which is *presented* as a restriction along the
comparison functor of Stacks 03G1.  An `𝒪`-module of Stacks 03LU is not presented that way: it
is a sheaf on the small étale site of the algebraic space, full stop.  This file supplies the
transport that closes that gap and states the presentation for a module.

## Main definitions

* `CategoryTheory.Functor.equalizerSubtypeEquivOfIso` transports, along the same isomorphism,
  the subtype of an object on which two parallel arrows of the functor agree.
* `AlgebraicGeometry.Space.moduleSectionsEquivEqualizer` is the same statement for the sheaf of
  sets underlying an `𝒪`-module, which is the module-level reading of Stacks 03M8.

## Implementation notes

The two transports are purely formal and independent of each other: the composite
`Γ(G) ≃ Γ(c^*P) ≃ {x : P(U) // t^*x = s^*x} ≃ {y : G(U) // t^*y = s^*y}` uses the first on the
left and the second on the right, and no compatibility between them is needed.  The first
applies the components of the isomorphism index by index; the second is `Equiv.subtypeEquiv` on
the component at the source of the two arrows, the predicate being carried across by naturality
and injectivity of the component at their target.

The sheaf `P` on the spaces-étale site which restricts to the given `G` is produced by the
inverse of the comparison equivalence of Stacks 03G1
(`AlgebraicGeometry.Space.comparisonFunctor_sheafEquivalence`) and the isomorphism is the counit
of that equivalence; nothing else about `P` is used, so no choice is made beyond the equivalence
itself.

The existence of the chart `U` with surjective structure morphism and of the relation chart `R`
is not assumed away: both are hypotheses here, in the shape in which
`AlgebraicGeometry.Space.exists_relationChart` and Stacks 03H6 produce them, so that a consumer
which has already produced a particular presentation can use its own.

Nothing here raises a compiler limit or disables a linter.

## References

* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v v' w u

namespace CategoryTheory.Functor

variable {J : Type v} [Category.{v'} J] {F G : J ⥤ Type w}

/-- **The subtype on which two parallel arrows of a functor to types agree transports along an
isomorphism of functors.**  For `f g : a ⟶ b` in the index category, the component of the
isomorphism at `a` carries the elements of `F.obj a` equalized by `F.map f` and `F.map g` onto
those of `G.obj a` equalized by `G.map f` and `G.map g`.

The predicate is carried across by naturality together with injectivity of the component at
`b`.  Together with `CategoryTheory.Functor.sectionsEquivOfIso` this transports an equalizer
presentation of the sections of `F` to one of the sections of `G`. -/
def equalizerSubtypeEquivOfIso (e : F ≅ G) {a b : J} (f g : a ⟶ b) :
    {x : F.obj a // F.map f x = F.map g x} ≃ {y : G.obj a // G.map f y = G.map g y} :=
  Equiv.subtypeEquiv (e.app a).toEquiv fun x => by
    rw [show (e.app a).toEquiv x = e.hom.app a x from rfl, ← NatTrans.naturality_apply,
      ← NatTrans.naturality_apply]
    exact ((e.app b).toEquiv.apply_eq_iff_eq).symm

end CategoryTheory.Functor

end
