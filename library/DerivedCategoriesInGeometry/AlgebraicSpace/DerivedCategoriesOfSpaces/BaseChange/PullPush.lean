/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PushComp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors

/-!
# Derived pullback and direct image of algebraic spaces as an adjoint pair of pseudofunctors

The derived pullbacks and derived direct images of the categories `D(𝒪_X)` of algebraic spaces form
an adjoint pair of pseudofunctors: they are functorial up to coherent isomorphisms, and the
isomorphisms of `R(-)_*` are conjugate to those of `L(-)^*`.  This is an instance of `PullPushData`
(`library/TriangulatedCategories/Mates/BaseChange.lean`), the setting in which [GL26, Section 7.2]
constructs the base change maps.  Its restriction to `D_qc` on quasi-compact quasi-separated spaces
is in `library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Qcqs.lean`
([GL26, Lemma 2.13]), and the base change maps are compared in
`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/BaseChangeMorphisms.lean`.

## Main definitions

* `DCAG.BaseChange.pullPushData`: `X ↦ D(𝒪_X)`, `Lf^* ⊣ Rf_*`, with the canonical
  isomorphisms `L(f ≫ g)^* ≅ Lf^* Lg^*` (Stacks 0D6D, `pullComp`) and `R(f ≫ g)_* ≅ Rg_* Rf_*`
  (Stacks 0D6E, `canonicalPushComp`).

## Main results

* `DCAG.BaseChange.pullPseudofunctor_pushComp`: the isomorphism
  `R(f ≫ g)_* ≅ Rg_* Rf_*` given by uniqueness of adjoints is `canonicalPushComp f g`.

## Implementation notes

The functors are on all of `D(𝒪_X)`.  `Lf^*` preserves `D_qc` (Stacks 08F4), and `Rf_*` does for `f`
quasi-compact and quasi-separated (Stacks 08FA).

## References

* [GL26] Lemma 2.13, Section 7.2
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 0D6E](https://stacks.math.columbia.edu/tag/0D6E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry AlgebraicGeometry.Space
  DCAG.CategoricalPreliminaries

namespace DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The adjoint pair of pseudofunctors `Lf^* ⊣ Rf_*` on the categories `D(𝒪_X)` of algebraic
spaces**, the data of [GL26, Section 7.2]: the composition isomorphisms are the canonical ones `L(f
≫ g)^* ≅ Lf^* Lg^*` and `R(f ≫ g)_* ≅ Rg_* Rf_*` ([Stacks, Tag 0D6D], [Stacks, Tag 0D6E]).  An
abbreviation, so that its fields reduce to the functors `AlgebraicSpace.pull` and
`AlgebraicSpace.push`. -/
abbrev pullPushData : PullPushData (AlgebraicSpaces B S hS) :=
  (pullPseudofunctor B S hS).toPullPushDataOfPushComp (fun f g ↦ canonicalPushComp f g)
    (fun a b c ↦ canonicalPushComp_assoc a b c) (fun f g ↦ conjugateEquiv_pullComp_hom f g)

/-- The isomorphism `R(f ≫ g)_* ≅ Rg_* Rf_*` given by uniqueness of adjoints is `canonicalPushComp f
g`, the one induced by the universal property of the right derived functor `R(f ≫ g)_*` ([Stacks,
Tag 0D6E]). -/
theorem pullPseudofunctor_pushComp {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pullPseudofunctor B S hS).pushComp f g = canonicalPushComp f g :=
  ((pullPseudofunctor B S hS).eq_pushComp (conjugateEquiv_pullComp_hom f g)).symm

end DCAG.BaseChange
