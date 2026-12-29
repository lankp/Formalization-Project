/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/Composition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPushforward.Existence
public import Preliminaries.Tags.StacksAttribute

/-! # Composition of unbounded total direct images

Let `f : (Sh(C), O_C) ⟶ (Sh(D), O_D)` and `g : (Sh(D), O_D) ⟶ (Sh(E), O_E)` be morphisms of
ringed topoi. Stacks 0D6E asserts `Rg_* ∘ Rf_* = R(g ∘ f)_*` as functors
`D(O_C) ⟶ D(O_E)`.

The equality of functors is expressed here as a natural isomorphism, and the isomorphism is
not chosen: a right derived functor is a left Kan extension along the localization
`Qh : K(O_C) ⥤ D(O_C)`, so `R(g ∘ f)_*` maps uniquely to any other functor equipped with a
transformation from degreewise `(g ∘ f)_*`. `derivedPushforwardCompUnit` is the transformation
that `Rg_* ∘ Rf_*` carries — the underived composition isomorphism of
`AlgebraicGeometry.RingedToposHom.pushforwardModulesCompIso`, followed by the two derived
units — and `derivedPushforwardComparison` is the induced map. The content of the tag is that
this canonical comparison is invertible, which is `derivedPushforwardComparison_isIso`.

## The criterion

Over a Grothendieck abelian category a functor on the unbounded homotopy category has a right
derived functor computed by K-injective complexes
(`DCAG.Cohomology.UnboundedComplexes.isIso_app_of_isKInjective`). The converse direction is
what makes a *given* candidate recognisable as the derived functor:
`DCAG.Cohomology.UnboundedComplexes.isRightDerivedFunctor_of_isIso_app_isKInjective` says
that a unit which is invertible at every K-injective complex already exhibits its target as
the right derived functor. Both halves rest on the fact that every object of `D(A)` is
isomorphic to the image of a K-injective complex.

Applied to `Rg_* ∘ Rf_*`, the three factors of `derivedPushforwardCompUnit` at a K-injective
complex `I` are: the underived composition isomorphism, which is invertible for every `I`;
the unit of `Rg_*` at `f_*I`; and `Rg_*` applied to the unit of `Rf_*` at `I`, which is
invertible because `I` is K-injective. So the whole criterion reduces to the single question
of whether the unit of `Rg_*` is invertible at `f_*I`.

## What is assumed

That last question is the mathematical content of Stacks 0D6E, and it is *not* formally
automatic: Stacks 093Y shows that `f_*` carries K-injective complexes of `O_C`-modules to
K-injective complexes of `O_D`-modules only when `f` is **flat**, because the identity
`Hom_{K(O_D)}(F, f_*I) = Hom_{K(O_C)}(f^*F, I)` is only useful when `f^*` is exact. The
unconditional proof in the source runs instead through the unbounded derived pullbacks: `Rg_*`
and `Rf_*` are right adjoint to `Lg^*` and `Lf^*` (Stacks 07A6), `Lf^* ∘ Lg^* = L(g ∘ f)^*`
(Stacks 0D6D), and the conclusion follows from uniqueness of adjoints. None of `Lf^*`
(Stacks 06YY), the adjunction (Stacks 07A6) or the composition of derived pullbacks
(Stacks 0D6D) is available **for this file's `AlgebraicGeometry.RingedToposHom`**, which is why
the hypothesis is carried here. All three *are* available for a morphism of ringed topoi
presented by a morphism of sites, `AlgebraicGeometry.RingedToposSiteHom`, and there Stacks 0D6E
is unconditional:
`DCAG.Cohomology.DerivedPullbackOnRingedTopoi.hasLeftDerivedFunctor_pullbackOnHomotopy`,
`derivedAdjunction`, `DCAG.Cohomology.DerivedPullbackCompositionOnTopoi.derivedPullbackCompIso`
and `isIso_derivedPushforwardComparison_unconditional` in
`DCAG.Cohomology.DerivedPushforwardCompositionOnTopoi`.

So the theorems below take the missing input as an explicit named hypothesis, in the shape
Stacks 093Y supplies it: that degreewise `f_*` preserves K-injectivity. Everything else — the
canonical comparison, its reduction to a pointwise question about K-injective complexes, and
the K-injective criterion itself — is proved. The two definitions
`pushforwardToDerivedCategory`, `derivedPushforwardCompUnit` and the comparison
`derivedPushforwardComparison` are unconditional.

## Main definitions

* `AlgebraicGeometry.RingedToposHom.pushforwardToDerivedCategory`: degreewise direct image on
  the unbounded homotopy category, followed by the localization to the derived category.

## References

* [Stacks Project, Tag 0D6E](https://stacks.math.columbia.edu/tag/0D6E)
* [Stacks Project, Tag 093Y](https://stacks.math.columbia.edu/tag/093Y)
* [Stacks Project, Tag 07A5](https://stacks.math.columbia.edu/tag/07A5)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.RingedToposHom

universe w w' w'' v u v' u' v'' u'' dX dY dZ

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  {Z : RingedTopos.{v'', u'', w''}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w''})]
  [HasSheafify X.J AddCommGrpCat.{w}] [HasSheafify Y.J AddCommGrpCat.{w'}]
  [HasSheafify Z.J AddCommGrpCat.{w''}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [Z.J.WEqualsLocallyBijective AddCommGrpCat.{w''}]

section Unit

variable [HasDerivedCategory.{dX} X.Modules] [HasDerivedCategory.{dY} Y.Modules]
  [HasDerivedCategory.{dZ} Z.Modules]

/-- Degreewise direct image of complexes of sheaves of modules along a morphism of ringed
topoi, read as a functor from the unbounded homotopy category of the source to the unbounded
derived category of the target. A right derived functor of this is `Rf_*`.

This is `DCAG.Cohomology.DerivedPushforward.pushforwardOnHomotopy` with the derived category
of the target left as an instance argument instead of being pinned to
`CategoryTheory.HasDerivedCategory.standard`. -/
abbrev pushforwardToDerivedCategory (f : RingedToposHom X Y) :
    HomotopyCategory X.Modules (ComplexShape.up ℤ) ⥤ DerivedCategory Y.Modules :=
  (pushforwardModules f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

end Unit

end AlgebraicGeometry.RingedToposHom

end
