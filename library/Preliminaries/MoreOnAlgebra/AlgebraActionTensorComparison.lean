/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/AlgebraActionTensorComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Adjunction.BaseChangeSquareAction
public import Preliminaries.MoreOnAlgebra.RestrictionIsoComputation
public import Preliminaries.MoreOnAlgebra.TensorMateFormula
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnitSquare

/-!
# The two algebra actions, reduced to one identity about the lax monoidal structure map

`Preliminaries.MoreOnAlgebra.Adjunction.BaseChangeSquareAction` proves, for an arbitrary square of
adjunctions with projection formulas on the two horizontal edges, that **the Beck--Chevalley mate
is a morphism of actions**; the form
`DCAG.CategoryTheory.BaseChange.action_comp_eq_of_tensorComparisonOfIso` needs only a 2-cell
identified with its mate and one identity relating a lax structure map to the comparison
`DCAG.CategoryTheory.BaseChange.tensorComparisonOfIso` of the two endofunctors.

This file instantiates that statement at the square

```
  R ---→ A
  |      |
  v      v
  R' --→ A ⊗_R R'
```

of derived categories, at four arbitrary models of derived extension of scalars.  Under the
instantiation

* the two actions of `DCAG.CategoryTheory.BaseChange.action` are `Dualizing.algebraActionLeft`
  and `Dualizing.algebraActionRight` of
  `Preliminaries.MoreOnAlgebra.AlgebraActionReduction`;
* the 2-cell is the inverse of `Dualizing.derivedBaseChangeSquareIso` and its mate is the inverse
  comparison `Dualizing.restrictionBaseChangeIsoGeneral` of [stacks 0661], which is
  `Dualizing.derivedBaseChangeSquareIso_mate_eq'` — unconditional;
* the lax structure map is `Dualizing.derivedTensorBaseChange`, the lax monoidal structure map `μ`
  of derived base change along `R → R'`, and the transformation of endofunctors is tensoring with
  `Dualizing.derivedBaseChangeAlgebraIso`.

So the projection-formula compatibility of [stacks 0E2A] — `Dualizing.KFlatAlgebraActionEq`, and
with it `Dualizing.UnitBridgeCompatibility` — follows from one identity, recorded here as
`Dualizing.TensorComparisonCompatibility`:

`μ_{X, A} ≫ tensorComparisonOfIso X = 𝟙_{X ⊗ᴸ_R R'} ⊗ derivedBaseChangeAlgebraIso`,

for `X` an object of `D(R)`.  Both sides of it are natural in `X`, and the variable `X` it has
to be checked at is a variable of `D(R)`, where a K-flat representative over `R` is available —
unlike in the earlier reductions of this directory, which asked for a K-flat representative over
`A`.  Two reductions of that variable are proved elsewhere and compose:
`Dualizing.tensorComparisonCompatibility_of_kFlat` restricts it to the classes of K-flat complexes
of `R`-modules, and `Dualizing.tensorComparisonCompatibility_of_restrict_extend` restricts it to
the objects `(Ff X)|_R` restricted from `D(A)`.

**What cannot be done.** The obligation is *not* reducible to its value at the regular module in
degree zero, although both of its sides are components of natural isomorphisms of two exact
direct-sum-preserving functors of `X` and `R[0]` is a compact generator of `D(R)`.  The dévissage
of `StacksFrontier/Homology/Devissage/CompactGeneratedNatTrans.lean` propagates *invertibility* of
one morphism of functors along the cell presentation of [stacks 09SN], and
`StacksFrontier/Homology/Devissage/CompactGeneratedNatTransEquality.lean` records why its analogue
for an *equality* of two morphisms of functors does not exist: the agreement locus of two such
morphisms is closed under isomorphisms, shifts and direct sums, but not under extension in a
distinguished triangle, since every sandwich through the two connecting morphisms satisfies the
whole of what agreement at the other two vertices imposes.  That both sides here are invertible
does not help — a morphism of functors that is invertible at a compact generator is invertible
everywhere, so adding a phantom to one of the two sides produces another invertible morphism
agreeing with it at `R[0]`.

**What is not done here.** `Dualizing.TensorComparisonCompatibility` is not proved.  What this
file changes is the shape of the remaining obligation: neither of the two units of [stacks 0A70],
neither bridge `Dualizing.derivedHomRestrictScalarsInternalHomIsoOfModel` of [stacks 0E2A], and
no derived-Hom base-change morphism of [stacks 0E1X] occurs in it — the factors are the two
projection formulas, the comparison of [stacks 0661], the square isomorphism, `μ`, and the base
change of the algebra.

## Implementation notes

The two algebra actions are read through `Dualizing.algebraActionLeft_app` and
`Dualizing.algebraActionRight_app`, which present them as explicit composites, and the abstract
statement is used in the form
`DCAG.CategoryTheory.BaseChange.comp_counit_eq_of_tensorComparisonOfIso`, whose two sides are
already bracketed the way those composites are: the bracketing is the one thing that is *not*
definitional here, associativity of composition being a field of `CategoryTheory.Category` rather
than a reduction.  The abstract statement is also the pointwise one — its lax structure map and
its transformation of the two tensor endofunctors are plain morphisms, not natural
transformations — because unifying the functors `Lg ⋙ TensM` and `Tens ⋙ Lg` against the
derived-category instantiation forces the elaborator to unfold
`DCAG.DerivedHom.derivedHomAdjunction`, which is not exposed.

`Dualizing.derivedExtendRestrictScalarsTensorFunctor_map` is the one unfolding that has to be
named: it rewrites the action of the projection formula's target on morphisms into the tensor
bifunctor of [stacks 0A63], which is what the naturality hypothesis of the abstract statement is
checked against.

The four `IsLeftDerivedFunctor` arguments are instance binders, as in
`Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnitSquare`, so that
the comparison of [stacks 0661] built here agrees on the nose with the one
`Dualizing.derivedBaseChangeSquareIso_mate_eq'` is stated for; `Dualizing.algebraActionLeft` and
`Dualizing.algebraActionRight` take the two over `R` and over `A` explicitly, and the section
instances are passed to them.

No `@[stacks]` attribute is placed here: the obligation is still open, so nothing in this file
covers a tag.

## References

* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0BZM](https://stacks.math.columbia.edu/tag/0BZM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DCAG.DerivedHom
open CochainComplex.DerivedExtensionScalars
open scoped ChangeOfRings

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

universe uR uA uRp uS uT w v

/-- Tensoring with the algebra computes its action on morphisms off the tensor bifunctor: the
projection formula's target `Dualizing.derivedExtendRestrictScalarsTensorFunctor` is the partial
application `DCAG.DerivedHom.DerivedHomAdjunction.tensorAt` of the bifunctor of
[stacks 0A63] at `Dualizing.derivedAlgebraSingle`, so this is one unfolding. -/
theorem derivedExtendRestrictScalarsTensorFunctor_map {S : Type uS} {T : Type uT} [CommRing S]
    [CommRing T] (g : S →+* T)
    {X Y : DerivedCategory (ModuleCat.{max w uS uT} S)} (h : X ⟶ Y) :
    (derivedExtendRestrictScalarsTensorFunctor.{uS, uT, w} g).map h =
      (derivedHomAdjunctionOverRing.{uS, max w uS uT, max w uS uT + 1} S).tensor.map
        ((h, 𝟙 (derivedAlgebraSingle.{uS, uT, w} g)) :
          (X, derivedAlgebraSingle.{uS, uT, w} g) ⟶
            (Y, derivedAlgebraSingle.{uS, uT, w} g)) :=
  rfl

end Dualizing

end
