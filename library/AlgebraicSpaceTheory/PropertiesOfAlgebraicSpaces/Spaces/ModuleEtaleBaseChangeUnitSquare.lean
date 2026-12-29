/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleEtaleBaseChangeUnitSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingModulesFlatBaseChange
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare

/-!
# The canonical étale base-change comparison, reduced to one unit square

Let

```
X' --i--> X
|f'       |f
Y' --g--> Y
```

be a cartesian square of algebraic spaces over a scheme `S` contained in a big fppf site `B`,
with `g` étale.  `AlgebraicGeometry.Space.moduleEtaleBaseChangeComparison` is the canonical
base-change comparison `(f_*F)|_{Y'} ⟶ f'_*(F|_{X'})` of the square, and Stacks 03LX for the
ordinary direct image — hence, by
`AlgebraicGeometry.Space.isIso_moduleHigherPushforwardEtaleBaseChangeComparison`, the whole of
Stacks 071Z — read as a statement about the canonical map is the assertion that it is
invertible.

`AlgebraicGeometry.Space.modulePushforwardEtaleBaseChangeIso` is an isomorphism with exactly
those endpoints, obtained from the sheaf-of-sets base-change isomorphism of Stacks 03LR,
part (1) by transporting the module structures; what is not known about it is that it *is* the
canonical comparison.  This file reduces that identification — and so the invertibility of the
canonical comparison — to a single equation between two morphisms of `𝒪_Y`-modules, in which
only the **units** of the two étale adjunctions occur.

## Main definitions

* `AlgebraicGeometry.Space.modulePushforwardSquareComparison`: the comparison
  `i_*f_* ⟶ f'_*g_*` of the two composite direct images around the square, which is the 2-cell
  whose mate `AlgebraicGeometry.Space.moduleBaseChangeMap` is.

## Implementation notes

*Why the units and not the counits.*  `AlgebraicGeometry.Space.moduleBaseChangeMap` is the mate
of the comparison of the two composite direct images across the two adjunctions of the
*horizontal*, étale morphisms, and `CategoryTheory.mateEquiv` builds that mate out of the unit
of one adjunction and the counit of the other.  Reading the mate backwards through the counit —
which is what `AlgebraicGeometry.Space.moduleBaseChangeMap_adjoint_split` does — would require a
computation of the counit of `AlgebraicGeometry.Space.modulePullbackAdjunction`, which this
development does not have.  `CategoryTheory.mateEquiv_symm_eq_of_unit` recognises a mate from
the square it makes with the two *units* instead, and the units are the computable ones.  So no
counit is needed here, and none is used.

*Why the transported spelling.*  The canonical comparison is stated with
`AlgebraicGeometry.Space.etaleModulePullback`, étale restriction, in the two horizontal slots,
whereas the mate is built from `AlgebraicGeometry.Space.modulePullback`; the two agree by
Stacks 03LW, `AlgebraicGeometry.Space.modulePullbackIsoEtaleModulePullback`, which is also how
`AlgebraicGeometry.Space.etaleModulePullbackAdjunction` is obtained from
`AlgebraicGeometry.Space.modulePullbackAdjunction`.
`CategoryTheory.mateEquiv_symm_whisker_eq_of_unit` is the recognition criterion read through
exactly that transport, so the hypothesis below is stated with the étale units throughout and
the conjugation by Stacks 03LW is discharged once, abstractly.

*Why the reduction is a term and not a tactic proof.*  The two sides are composites of functors
between the module categories of four algebraic spaces, and a `rw` against the definition of
`AlgebraicGeometry.Space.moduleEtaleBaseChangeComparison` produces a motive whose kernel check
runs out of its budget.  The statement of
`CategoryTheory.mateEquiv_symm_whisker_eq_of_unit` is definitionally the statement proved here,
so a single application with its arguments written out is accepted at once.  This is the same
factorization — abstract lemma over opaque functors, one instantiation — that
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ModuleBaseChangeMate.lean` records
as necessary in this
area.

*What is still owed.*  The unit square itself.  It is an equation between two morphisms
`f_*F ⟶ g_*f'_*(F|_{X'})` of `𝒪_Y`-modules, so it can be checked on sections; both sides are
built from the unit of étale restriction, the base-change isomorphism of Stacks 03LR, part (1)
and the comparison of direct images along a composite, and on sections each of those is a
reindexing of sections along a canonical projection.  No `@[stacks]` attribute moves here: the
tags of Stacks 03LX and Stacks 071Z stay where they were.

## References

* [Stacks Project, Tag 071Z](https://stacks.math.columbia.edu/tag/071Z)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
* [Stacks Project, Tag 03LR](https://stacks.math.columbia.edu/tag/03LR)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X X' Y Y' : AlgebraicSpaces B S hS} (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)

/-- **The comparison `i_*f_* ⟶ f'_*g_*` of the two composite direct images around a commutative
square** of algebraic spaces: both composites are the direct image along the common composite
`X' ⟶ Y` of the square, by the direct-image half of Stacks 03LU.

This is the 2-cell whose mate, across the two adjunctions of the horizontal morphisms,
`AlgebraicGeometry.Space.moduleBaseChangeMap` is. -/
def modulePushforwardSquareComparison (comm : i ≫ f = f' ≫ g) :
    modulePushforward B S hS i ⋙ modulePushforward B S hS f ⟶
      modulePushforward B S hS f' ⋙ modulePushforward B S hS g :=
  (modulePushforwardCompIso B S hS i f).hom ≫
    eqToHom (congrArg (fun k : X' ⟶ Y => modulePushforward B S hS k) comm) ≫
    (modulePushforwardCompIso B S hS f' g).inv

end AlgebraicGeometry.Space

end
