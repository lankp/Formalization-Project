/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleSiteBaseChangeHorizontal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleBaseChangeMate
public import SchemeTheory.Descent.AssociatedModule.NatIsoSquare
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyBaseChange
public import Preliminaries.ModulesOnSites.Spaces.SmallEtaleFlatTopos
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Preliminaries.CohomologyOnSites.DerivedPullback.ExactnessOfPullback
public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdditivityOfDirectAndInverseImage
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedTopoi
public import Preliminaries.ModulesOnSites.Sites.RingedLocalization.FlatPullbackExact
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.BaseChangeMateHorizontalPasting

/-!
# Horizontal pasting of the degree-zero base change map of algebraic spaces

Two commutative squares of algebraic spaces sharing a vertical edge paste to a commutative
rectangle:

```
        g''        g'
  X'' ———→ X' ———→ X
   | f''     | f'    | f
   v         v       v
  Y'' ———→ Y' ———→ Y
         h         g
```

The degree-zero base change map `AlgebraicGeometry.Space.siteBaseChangeMap` of the rectangle is
the composite of the two base change maps of the squares, read through the comparisons of
Stacks 03LU for the two composite horizontal inverse images.  This is Stacks 0E47 in degree zero
on the small étale site.

## Main results

* `DCAG.CategoryTheory.squareComparison_app_of_eq`: the abstract pasting law of
  `DCAG.Cohomology.DerivedBaseChangePasting.squareComparison_horizontal`, restated so that
  the three square comparisons enter as transformations identified with their three factors by
  an equation of natural transformations.

The five lemmas named `sitePasting_*` are the hypotheses of `squareComparison_horizontal`.

## Implementation notes

The base change map is the mate, across the two vertical adjunctions, of the comparison of the
two composite inverse images
(`AlgebraicGeometry.Space.conjugateEquiv_siteInverseImageSquareComparison`, Stacks 03D8 at a
square), so the pasting law reduces to that for the comparisons, and that in turn to the
associativity pentagon of Stacks 03LU used three times and the compatibility of the comparison
with an equality of either of its morphisms.  Both reductions are
`DCAG.Cohomology.BaseChange.mate_horizontal` and `squareComparison_horizontal`, stated with
every functor a variable.

At these functors the kernel does not decide
`(x ≫ y ≫ z).app M ≡ x.app M ≫ y.app M ≫ z.app M`, while the same identification between natural
transformations is one delta step; hence `DCAG.CategoryTheory.squareComparison_app_of_eq`, and
the five hypotheses are stated in the idiom of `squareComparison_horizontal`, each in its own
declaration.  The three comparisons whose source is a threefold composite are taken at
`AlgebraicGeometry.Space.siteInverseImageComp'`, which carries the bracketing as a propositional
equality of morphisms.

## References

* [Stacks Project, Tag 0E47](https://stacks.math.columbia.edu/tag/0E47)
* [Stacks Project, Tag 0736](https://stacks.math.columbia.edu/tag/0736)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03D8](https://stacks.math.columbia.edu/tag/03D8)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor
open DCAG.Cohomology.DerivedBaseChangePasting (transportNatTrans
  squareComparison_horizontal)

namespace DCAG.CategoryTheory

/-- The horizontal pasting of three square comparisons, with each square comparison an opaque
transformation `α`, `α₂`, `α₀` identified with its three factors by an equation of natural
transformations: `DCAG.Cohomology.DerivedBaseChangePasting.squareComparison_horizontal`
read at an object. -/
theorem squareComparison_app_of_eq
    {X X' X'' Y Y' Y'' : Type*} [Category* X] [Category* X'] [Category* X'']
    [Category* Y] [Category* Y'] [Category* Y'']
    {H : X ⥤ X'} {H' : X' ⥤ X''} {Hc : X ⥤ X''}
    {F : X ⥤ Y} {F' : X' ⥤ Y'} {F'' : X'' ⥤ Y''}
    {G : Y ⥤ Y'} {G' : Y' ⥤ Y''} {Gc : Y ⥤ Y''}
    {P P₂ : X ⥤ Y'} {Q Q₂ : X' ⥤ Y''} {R R₂ : X ⥤ Y''}
    (nH : H ⋙ H' ≅ Hc) (nG : G ⋙ G' ≅ Gc)
    (a : H ⋙ F' ≅ P) (b : F ⋙ G ≅ P₂)
    (a' : H' ⋙ F'' ≅ Q) (b' : F' ⋙ G' ≅ Q₂)
    (a₀ : Hc ⋙ F'' ≅ R) (b₀ : F ⋙ Gc ≅ R₂)
    (esq : P = P₂) (esq' : Q = Q₂) (eouter : R = R₂)
    (α : H ⋙ F' ⟶ F ⋙ G) (α₂ : H' ⋙ F'' ⟶ F' ⋙ G') (α₀ : Hc ⋙ F'' ⟶ F ⋙ Gc)
    (hα : α = a.hom ≫ transportNatTrans esq ≫ b.inv)
    (hα₂ : α₂ = a'.hom ≫ transportNatTrans esq' ≫ b'.inv)
    (hα₀ : α₀ = a₀.hom ≫ transportNatTrans eouter ≫ b₀.inv)
    (M : X)
    (hsplit : F''.map (nH.inv.app M) ≫
        (a'.hom.app (H.obj M) ≫ (transportNatTrans esq').app (H.obj M) ≫
          b'.inv.app (H.obj M)) ≫
        G'.map (a.hom.app M ≫ (transportNatTrans esq).app M ≫ b.inv.app M) ≫
        nG.hom.app (F.obj M) =
      a₀.hom.app M ≫ (transportNatTrans eouter).app M ≫ b₀.inv.app M) :
    F''.map (nH.inv.app M) ≫ α₂.app (H.obj M) ≫ G'.map (α.app M) ≫
        nG.hom.app (F.obj M) =
      α₀.app M := by
  subst hα
  subst hα₂
  subst hα₀
  simpa only [NatTrans.comp_app] using hsplit

end DCAG.CategoryTheory

end
