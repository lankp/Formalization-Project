/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpacesEtaleGlobalSectionsFork.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleCounitFork
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Global sections of a sheaf on the spaces-étale site as an equalizer over a chart

Let `X` be an algebraic space over a scheme `S` contained in a big fppf site `B`, let `U` be an
étale scheme chart of `X` whose structure morphism is surjective on points, and let `R` be an
étale scheme chart with two morphisms `t, s : R ⟶ U` exhibiting it as `U ×_X U`.  Stacks 03M8
presents the sections of a sheaf over `X` as the equalizer of the two restrictions to `R` of its
sections over `U`.  This file states that presentation **on global sections**, in the two forms
a consumer asks for: as a limiting fork at the terminal object of the spaces-étale site, and as
a bijection of the type of sections of the underlying presheaf with a subtype of the sections
over `U`.

The spaces-étale site of `X` has `X` itself as a terminal object
(`AlgebraicGeometry.Space.SpacesEtale.isTerminal_idObj`), so a global section of a sheaf on that
site is a section over that terminal object, and the fork of Stacks 03M8 at the terminal object
is the sequence `Γ(X, ℱ) → ℱ(U) ⇉ ℱ(R)` of the source.  Both statements below are therefore
instances of the computation already carried out in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/PushforwardPresentationExact.lean`;
what is added is the
terminal object as the place to evaluate it, and the passage from a limiting fork in `Type u` to
a bijection with a subtype, which is the shape in which
`AlgebraicGeometry.Space.LimitSituation.isSectionsColimit_of_equalizerPresentation` consumes the
presentation.

## Main definitions

* `CategoryTheory.Limits.Fork.IsLimit.ptEquivSubtype`: the vertex of a limiting fork in `Type v`
  is in bijection with the subtype of the elements of its source on which the two parallel maps
  agree.

  `P(X) → P(U) ⇉ P(R)`

  is a limit, the first arrow being restriction along the structure morphism of `U` and the two
  parallel arrows restriction along `t` and along `s`.
* `AlgebraicGeometry.Space.sectionsComparisonEquivEqualizer` is the equalizer presentation with
  the global sections computed over the **small** étale site, which is the site an `𝒪`-module of
  Stacks 03LU lives on.

## Implementation notes

*Why the fork at the terminal object is not a new computation.*  The covering used is the
one-element family given by the unique morphism `U ⟶ X` of the site, which is surjective on
points exactly because the structure morphism of `U` is
(`AlgebraicGeometry.Space.SpacesEtale.toSpaces_map_from_idObj`), and the fibre product of that
morphism with itself is the hypothesis `hR` on the nose.  So
`AlgebraicGeometry.Space.isLimitForkOfSurjectiveSingleton` applies with no geometry beyond what
the hypotheses already carry, and neither
`AlgebraicGeometry.Space.isLimitForkOfEtalePresentation` nor its product form is needed: those
exist to handle a *general* object `W` of the site, where the fibre products `W ×_X U` and
`W ×_X R` have to be produced.

*Why the passage to the small étale site needs the sheaf condition.*  An `𝒪`-module of
Stacks 03LU lives on the *small* étale site, whose objects are the étale *scheme* charts and
which has **no terminal object**; its global sections are the sections of the underlying
presheaf over that site.  Identifying those with the sections over the terminal object of the
spaces-étale site is `AlgebraicGeometry.Space.bijective_restrictSectionsToCharts`, and it is not
an instance of `CategoryTheory.Functor.bijective_sectionsPrecomp`: that asks the opposite of
`AlgebraicGeometry.Space.comparisonFunctor` to be initial, which would mean every object of the
spaces-étale site admits a morphism *to* an étale scheme chart, and `X` itself does not.  For a
presheaf which is not a sheaf the statement is false — restriction to the charts forgets the
sections over `X` entirely — so the proof uses the sheaf condition, at the chart `U` for
injectivity and at a chart covering of each `V ×_X U` for surjectivity.

*What is left to reach a module.*  The statements below are for a sheaf on the spaces-étale
site, and read on the small étale site through restriction along the comparison functor.  A
`Modules.{u, u}` object is not presented that way: it is a sheaf on the small étale site, and
identifying it with the restriction of its extension is the counit of the comparison equivalence
of Stacks 03G1 (`AlgebraicGeometry.Space.comparisonFunctor_sheafEquivalence`).  Transporting the
bijection below along that isomorphism of functors to types is not done here.

Nothing here raises a compiler limit or disables a linter.

## References

* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
* [Stacks Project, Tag 03G0](https://stacks.math.columbia.edu/tag/03G0)
* [Stacks Project, Tag 03H7](https://stacks.math.columbia.edu/tag/03H7)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v v' w w' t u

namespace CategoryTheory.Limits

/-- **The vertex of a limiting fork in `Type v` is the subtype on which the two parallel maps
agree.**  The forward map is the arrow of the fork, which lands in that subtype by the fork's
own commutation; the inverse is the lift of the fork on a one-element type determined by an
element of the subtype.

Both halves of the inverse property are `CategoryTheory.Limits.Fork.IsLimit.lift'` read at the
unique element of `PUnit`, together with the uniqueness clause
`CategoryTheory.Limits.Fork.IsLimit.hom_ext`. -/
def Fork.IsLimit.ptEquivSubtype {X Y : Type v} {f g : X ⟶ Y} {c : Fork f g}
    (hc : IsLimit c) : c.pt ≃ {x : X // f x = g x} where
  toFun p := ⟨c.ι p, ConcreteCategory.congr_hom c.condition p⟩
  invFun y := (Fork.IsLimit.lift' hc (↾(fun _ : PUnit.{v + 1} => y.1)) (by ext _; exact y.2)).1
    PUnit.unit
  left_inv p := by
    dsimp only
    refine ConcreteCategory.congr_hom (Fork.IsLimit.hom_ext hc
      (l := ↾(fun _ : PUnit.{v + 1} => p)) ?_) PUnit.unit
    exact (Fork.IsLimit.lift' hc (↾(fun _ : PUnit.{v + 1} => c.ι p))
      (by ext _; exact ConcreteCategory.congr_hom c.condition p)).2
  right_inv y := Subtype.ext (by
    dsimp only
    exact ConcreteCategory.congr_hom (Fork.IsLimit.lift' hc
      (↾(fun _ : PUnit.{v + 1} => y.1)) (by ext _; exact y.2)).2 PUnit.unit)

end CategoryTheory.Limits

end
