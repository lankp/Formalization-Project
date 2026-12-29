/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/BaseChangeMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
import Preliminaries.Tags.StacksAttribute

/-!
# The derived base change map

A commutative square of ringed spaces

```
X' --g'--> X
|          |
f'         f
v          v
S' --g-->  S
```

determines a canonical morphism of functors `Rf_* ⋙ Lg^* ⟶ Lg'^* ⋙ Rf'_*` on the unbounded
derived category of `𝒪_X`-modules.  It is the mate, under the derived adjunctions
`Lf^* ⊣ Rf_*` and `Lf'^* ⊣ Rf'_*`, of the comparison `Lg^* ⋙ Lf'^* ⟶ Lf^* ⋙ Lg'^*` of the two
iterated derived pullbacks, that is, the transpose of the derived pullback along `g'` of the
derived counit `Lf^* (Rf_* K) ⟶ K`.

Everything is stated for the canonical derived pullbacks and pushforwards of Tag 079W, which
exist for every morphism of ringed spaces, so the only data are the four morphisms of the square
and the commutativity of it.

## Main definitions

* `DCAG.Cohomology.DerivedBaseChange.derivedPullbackCompIsoLeft` identifies the iterated derived
  pullback
  `Lg^* ⋙ Lf'^*`, down the left and along the bottom of the square, with the derived pullback
  along the common composite.
* `DCAG.Cohomology.DerivedBaseChange.derivedPullbackSquare` is the comparison of the two iterated
  derived
  pullbacks, read as a two-square.
* `DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeSquare` is the canonical morphism of
  functors.
* `DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap` is its component at an object, which
  is the derived base
  change map `Lg^* (Rf_* K) ⟶ Rf'_* (Lg'^* K)`.

## Main results

* `DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap_adjoint` identifies the adjoint of the
  base change map
  with that derived pullback of the counit, so clients can reason about the canonical map
  without unfolding its definition.
* `DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap_naturality`: naturality in the complex,
  which the
  two-square formulation supplies.

## Implementation notes

*How the square enters.*  Commutativity of the square says `g' ≫ f = f' ≫ g`, and what the
construction uses of it is that the two iterated derived pullbacks `Lg^* ⋙ Lf'^*` and
`Lf^* ⋙ Lg'^*` are both derived pullback along that one morphism.  Each of the two is identified
with `L(g' ≫ f)^*` by the composition formula of Tag 0D5S,
`DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical`, at `(f', g)` and at `(g', f)`
  respectively.
Only the first needs the equality of composites, and `derivedPullbackCompIsoLeft` carries it; it
is the single transport in the file.

*Why the mate, rather than a bare morphism.*  `CategoryTheory.mateEquiv` is the bijection
between two-squares across a pair of adjunctions, so the base change map comes out as a
morphism of functors with its naturality already proved, and `derivedBaseChangeMap_adjoint`
records that its component is the transpose of the pullback of the counit, which is the
description the source gives.

*Why the derived functors are not hypotheses.*  Both derived pullback and derived pushforward
are everywhere defined for a morphism of ringed spaces —
  `DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback` by the
K-flat resolving datum of Tag 06YJ,
  `DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward` by K-injective
resolutions — and `DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction` is the
  resulting adjunction `Lf^* ⊣ Rf_*`
for an arbitrary `f`.  The composition isomorphisms are likewise unconditional, by
`DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical`, so none of the derived
functors, adjunctions or composition isomorphisms is a parameter of the statements.

*Why the mate layer is still parametric.*  The `DCAG.Cohomology.DerivedBaseChange.Mate` namespace
  keeps the
construction over abstract functors and adjunctions, and the canonical declarations instantiate
it.  That is not generality for its own sake:
  `DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback` and
`DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward` are `abbrev`s over total
  derived functors, and rewriting
inside a goal that mentions four of them at once builds a proof term the kernel cannot check in
its budget.  Proving each mate identity once with the functors as variables and then applying
it keeps every canonical proof term a single application.

*One spelling for the category of module sheaves.*  The categories are written
`SheafOfModules.{u} (structureSheafRing X)`, which is the spelling in the declared type of
`DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback`, and not the `abbrev`
`ModuleSheaves X` for it, so that every type here is syntactically the one the imported
statements carry.

Do not read that as a diagnosis of a kernel timeout.  `ModuleSheaves` is a `noncomputable
abbrev` for `SheafOfModules.{u} (structureSheafRing _)` in `RingedSpaceModuleAdjunction`, and
the two types and their `Category` instances are `rfl`-equal in under a second; a statement
mixing them is not thereby out of reach.  What does defeat the kernel in this area, notably at
the square's degreewise comparison, is recorded in the implementation notes of
`StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/`
`DegreewiseAndDerivedPullbackSquare.lean`.

## References

* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpaceModuleAdjunction DCAG.DerivedPullback.Composition

namespace DCAG.Cohomology.DerivedBaseChange

universe u

attribute [local instance] HasDerivedCategory.standard

noncomputable section

namespace Mate

variable {X' X S' S : RingedSpace.{u, u}}
  {Lf : DerivedCategory (SheafOfModules.{u} (structureSheafRing S)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
  {Lg : DerivedCategory (SheafOfModules.{u} (structureSheafRing S)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing S'))}
  {Lf' : DerivedCategory (SheafOfModules.{u} (structureSheafRing S')) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X'))}
  {Lg' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X'))}
  {Lc : DerivedCategory (SheafOfModules.{u} (structureSheafRing S)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X'))}
  {Rf : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing S))}
  {Rf' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X')) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing S'))}
  (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf')
  (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)

/-- The comparison `Lg^* ⋙ Lf'^* ⟶ Lf^* ⋙ Lg'^*` of the two iterated derived pullbacks around
the square, read as a two-square.  Both composites are derived pullback along the common
composite of the square, and the comparison is the resulting isomorphism. -/
def derivedPullbackSquare : TwoSquare Lg Lf Lf' Lg' :=
  TwoSquare.mk _ _ _ _ (eg.hom ≫ ef.inv)

/-- The canonical derived base change morphism of functors
`Rf_* ⋙ Lg^* ⟶ Lg'^* ⋙ Rf'_*`: the mate of the comparison of the two iterated derived
pullbacks. -/
def derivedBaseChangeSquare : TwoSquare Rf Lg' Lg Rf' :=
  mateEquiv adjf adjf' (derivedPullbackSquare eg ef)

/-- The canonical derived base change map `Lg^* (Rf_* K) ⟶ Rf'_* (Lg'^* K)` at an object of the
unbounded derived category. -/
def derivedBaseChangeMap (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    Lg.obj (Rf.obj K) ⟶ Rf'.obj (Lg'.obj K) :=
  (derivedBaseChangeSquare adjf adjf' eg ef).app K

/-- Under the adjunction `Lf'^* ⊣ Rf'_*`, the base change map is the derived pullback of the
counit, transported across the two composition isomorphisms.  This is
`CategoryTheory.mateEquiv_counit`, the defining property of the mate at a component. -/
@[simp]
theorem derivedBaseChangeMap_adjoint
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    (adjf'.homEquiv (Lg.obj (Rf.obj K)) (Lg'.obj K)).symm
        (derivedBaseChangeMap adjf adjf' eg ef K) =
      eg.hom.app (Rf.obj K) ≫ ef.inv.app (Rf.obj K) ≫ Lg'.map (adjf.counit.app K) := by
  simp only [derivedBaseChangeMap, derivedBaseChangeSquare]
  rw [Adjunction.homEquiv_counit, mateEquiv_counit]
  simp only [derivedPullbackSquare, NatTrans.comp_app, Category.assoc]

/-- The derived base change map is natural in the complex. -/
theorem derivedBaseChangeMap_naturality
    {K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))} (u : K ⟶ L) :
    Lg.map (Rf.map u) ≫ derivedBaseChangeMap adjf adjf' eg ef L =
      derivedBaseChangeMap adjf adjf' eg ef K ≫ Rf'.map (Lg'.map u) :=
  (derivedBaseChangeSquare adjf adjf' eg ef).naturality u

end Mate

section Canonical

variable {X' X S' S : RingedSpace.{u, u}}
  (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (sq : g' ≫ f = f' ≫ g)

/-- The iterated derived pullback `Lg^* ⋙ Lf'^*`, down the left and along the bottom of the
square, identified with the derived pullback along the common composite `g' ≫ f = f' ≫ g`.

This is the composition formula of Tag 0D5S at `(f', g)`, transported along the commutativity of
the square. -/
def derivedPullbackCompIsoLeft :
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g ⋙
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f' ≅
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (g' ≫ f) :=
  derivedPullbackCompIsoCanonical f' g ≪≫
    eqToIso (congrArg (fun h : X' ⟶ S =>
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback h) sq.symm)

/-- The comparison `Lg^* ⋙ Lf'^* ⟶ Lf^* ⋙ Lg'^*` of the two iterated derived pullbacks around
a commutative square of ringed spaces, read as a two-square. -/
def derivedPullbackSquare :
    TwoSquare (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f')
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g') :=
  Mate.derivedPullbackSquare (derivedPullbackCompIsoLeft g' f' f g sq)
    (derivedPullbackCompIsoCanonical g' f)

/-- The canonical derived base change morphism of functors
`Rf_* ⋙ Lg^* ⟶ Lg'^* ⋙ Rf'_*` attached to a commutative square of ringed spaces: the mate,
under the derived adjunctions of Tag 079W, of the comparison of the two iterated derived
pullbacks. -/
def derivedBaseChangeSquare :
    TwoSquare (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g')
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g)
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f') :=
  Mate.derivedBaseChangeSquare (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction
    f)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f')
      (derivedPullbackCompIsoLeft g' f' f g sq)
    (derivedPullbackCompIsoCanonical g' f)

/-- `DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeSquare` is the mate, under the two
derived adjunctions of Tag 079W, of the comparison
`DCAG.Cohomology.DerivedBaseChange.derivedPullbackSquare` of the two iterated derived
pullbacks.  This is its definition; it is recorded as a lemma so that the two delta steps through
the `Mate` namespace are paid once rather than inside each consumer's goal, where the kernel has
to re-check them against the derived-functor terms. -/
theorem derivedBaseChangeSquare_eq_mateEquiv :
    derivedBaseChangeSquare g' f' f g sq =
      mateEquiv (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f)
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f')
        (derivedPullbackSquare g' f' f g sq) :=
  rfl

/-- **The derived base change map** `Lg^* (Rf_* K) ⟶ Rf'_* (Lg'^* K)` of a commutative square
of ringed spaces, at an object of the unbounded derived category.  It is adjoint to the derived
pullback along `g'` of the derived counit `Lf^* (Rf_* K) ⟶ K`, after identifying the two
iterated derived pullbacks. -/
@[stacks 08HY "derived_base_change_map",
  sga "4 XVII 4.1.5" "ringed spaces",
  sga "4 XVII 4.1.4" "ringed spaces case"]
def derivedBaseChangeMap (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g).obj
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K) ⟶
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f').obj
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g').obj K) :=
  Mate.derivedBaseChangeMap (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f')
      (derivedPullbackCompIsoLeft g' f' f g sq)
    (derivedPullbackCompIsoCanonical g' f) K

/-- Under the derived adjunction `Lf'^* ⊣ Rf'_*`, the base change map is the derived pullback
of the counit, transported across the two composition isomorphisms. -/
@[simp, stacks 08HY "adjoint characterization of the canonical map"]
theorem derivedBaseChangeMap_adjoint
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f').homEquiv
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g).obj
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K))
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g').obj K)).symm
        (derivedBaseChangeMap g' f' f g sq K) =
      (derivedPullbackCompIsoLeft g' f' f g sq).hom.app
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K) ≫
        (derivedPullbackCompIsoCanonical g' f).inv.app
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K) ≫
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g').map
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f).counit.app K) :=
  Mate.derivedBaseChangeMap_adjoint
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f')
      (derivedPullbackCompIsoLeft g' f' f g sq)
    (derivedPullbackCompIsoCanonical g' f) K

include sq in
/-- **The two readings of the derived pullback along the diagonal of a commutative square
agree.**  This is the functor equality `derivedPullbackCompIsoLeft` transports along, named so
that a consumer can present the *same* proof term rather than a second proof of the same
equality: `congrArg (fun q => derivedPullback q) sq` cannot be elaborated against a written-out
expected type, so every consumer has to be handed this one. -/
theorem derivedPullback_diagonal_eq :
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (f' ≫ g) =
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (g' ≫ f) :=
  congrArg (fun q : X' ⟶ S =>
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback q) sq.symm

/-- `derivedPullbackCompIsoLeft` is the composition isomorphism of Tag 0D5S followed by the
transport along the commutativity of the square.  One unfolding step. -/
theorem derivedPullbackCompIsoLeft_eq_trans :
    derivedPullbackCompIsoLeft g' f' f g sq =
      derivedPullbackCompIsoCanonical f' g ≪≫
        eqToIso (derivedPullback_diagonal_eq g' f' f g sq) :=
  rfl

/-- The derived base change map is natural in the complex. -/
theorem derivedBaseChangeMap_naturality
    {K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))} (u : K ⟶ L) :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g).map
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).map u) ≫
        derivedBaseChangeMap g' f' f g sq L =
      derivedBaseChangeMap g' f' f g sq K ≫
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f').map
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g').map u) :=
  Mate.derivedBaseChangeMap_naturality
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f')
      (derivedPullbackCompIsoLeft g' f' f g sq)
    (derivedPullbackCompIsoCanonical g' f) u

end Canonical

end

end DCAG.Cohomology.DerivedBaseChange

end
