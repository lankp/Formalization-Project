/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomBicomplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Data.Int.Interval
public import Preliminaries.DerivedCategories.HomotopyCategory.Minus
public import Preliminaries.DerivedCategories.Resolution.InjectiveResolution
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplex
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Hom bicomplex of two cochain complexes

Let `C` be an abelian category, and let `K` and `I` be `ℤ`-graded cochain complexes of `C`.
Applying the additive bifunctor `(X, Y) ↦ Hom_C(X, Y)` to `K` and `I` — with `K` placed in the
contravariant slot via the opposite complex, so that the degree `p` term of the first argument is
`K⁻ᵖ` — produces the bicomplex of abelian groups whose `(p, q)` term is `Hom_C(K⁻ᵖ, Iᑫ)`.

When `K` is bounded above and `I` is bounded below, only finitely many terms of this bicomplex
are nonzero on each diagonal `p + q = n`: boundedness above of `K` bounds `p` from below and
boundedness below of `I` bounds `p` from above along the diagonal. Finite diagonals are exactly
what the existence of the total complex requires when only finite coproducts are available, so
the total complex `⊕_{p + q = n} Hom_C(K⁻ᵖ, Iᑫ)` exists.

This is the bicomplex used to build the two spectral sequences converging to `Ext`
[Stacks 07AA], where `I` is taken to be an injective resolution of a single module; for that
use, `CochainComplex.injectiveResolutionSingle` provides the resolution.

## Main definitions

* `CochainComplex.homBicomplex`: the bicomplex `(p, q) ↦ Hom_C(K⁻ᵖ, Iᑫ)`.

## Implementation notes

The bicomplex carries no `@[stacks]` attribute. [Stacks 07AA] is the pair of spectral sequences
converging to `Ext`, which is not proved here; what is proved here is the boundedness
bookkeeping that the construction of those spectral sequences rests on, together with the
existence of the resolution they are built from. Tagging either declaration with 07AA would
claim the spectral sequences.

The two boundedness hypotheses are the object properties `CochainComplex.minus` (bounded above)
and `CochainComplex.plus` (bounded below), each an existential over a bound rather than a bound
carried as data, matching [Stacks 013H]. For an injective resolution the second is already
available as the field `CochainComplex.InjectiveResolution.boundedBelow`, so the diagonals of
`homBicomplex K R.cocomplex` are finite by
`homBicomplex_finite_diagonals K _ hK R.boundedBelow n`.

The group-valued bifunctor is `CategoryTheory.preadditiveCoyoneda`, whose values lie in
`AddCommGrpCat.{v}` for `Category.{v} C`; `v` is therefore free and is merely carried by the
statements, never computed from them, so no `max` constraint arises. The contravariant slot is
filled through `CochainComplex.opEquivalence`, which reindexes by negation, so the degree `p`
term of the first argument is `op (K.X (-p))` — this identification and the identification of
the `(p, q)` term of the bicomplex with the corresponding `preadditiveCoyoneda` value are both
`rfl`, which is why the two vanishing lemmas are terms rather than rewrites.

`injectiveResolutionSingle` chooses a resolution with `Exists.choose`; the resolution of an
object is not unique, and no statement here depends on which one is taken.

## References

* [Stacks, Tag 013H](https://stacks.math.columbia.edu/tag/013H)
* [Stacks, Tag 013K](https://stacks.math.columbia.edu/tag/013K)
* [Stacks, Tag 07AA](https://stacks.math.columbia.edu/tag/07AA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The Hom bicomplex of two cochain complexes `K` and `I` of an abelian category: the bicomplex
of abelian groups whose `(p, q)` term is `Hom_C(K⁻ᵖ, Iᑫ)`, obtained by applying the additive
bifunctor `Hom_C(-, -)` to the opposite complex of `K` and to `I`. -/
public noncomputable def homBicomplex (K I : CochainComplex C ℤ) :
    HomologicalComplex₂ AddCommGrpCat (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (((preadditiveCoyoneda (C := C)).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj
    ((CochainComplex.opEquivalence C).functor.obj (op K))).obj I

end CochainComplex
