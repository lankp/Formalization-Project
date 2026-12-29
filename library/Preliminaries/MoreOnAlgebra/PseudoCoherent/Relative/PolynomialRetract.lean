/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherent/Relative/PolynomialRetract.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.RingTheory.Polynomial.Basic
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs

@[expose] public section

/-!
# Derived tensor product along evaluation of a polynomial ring at zero

Let `R[x] → R` be evaluation at zero. An object `K` of `D(R)`, regarded as an object of `D(R[x])`
through that map, has derived tensor product with `R` isomorphic, in `D(R)`, to the biproduct of
`K` and its shift by one. So `R` is a retract of its own base change along `R[x] → R`, up to the
shift, and nothing is lost by adjoining a variable and evaluating it at zero.

## Main definitions

* `PseudoCoherence.DerivedTensoringDatum`, `PseudoCoherence.KFlatDerivedTensoringDatum`: the
  data of a derived tensor product on `D(R)`, as the lemma's hypothesis.

## Implementation notes

Mathlib does not package the derived tensor product on `D(R)`, so it is a hypothesis: a
bifunctor together with the comparison maps to termwise tensor product and the universal
property making each `- ⊗ᴸ M[0]` the total left derived functor of `- ⊗ M`. Those data pin the
bifunctor down as *the* derived tensor product, and the K-flat computation rule is what lets it
be evaluated on a resolution. The statement quantifies over every such datum, so a caller
holding any construction of the derived tensor product can apply it.

The argument is the short exact sequence `0 → R[x] --·x--> R[x] → R → 0` of `R[x]`-modules,
tensored with a K-flat resolution of `K` extended along `R → R[x]`. Multiplication by `x`
becomes zero after tensoring with `R`, so the resulting distinguished triangle splits, and
tag 06Y1 supplies K-flatness of the extended resolution while 06Y4 supplies the resolution.

Tags 06Y1 and 06Y4 belong to Chapter 15 sections 59 and 60, and 0652 to section 66; their
providers are `library/Preliminaries/MoreOnAlgebra/KFlat/{BaseChange,Resolution}.lean` and
`library/Preliminaries/MoreOnAlgebra/TorAmplitude/Defs.lean`, which this module cites rather than
restating.

## References

* [The Stacks Project, Lemma 15.82.1 (065F)](https://stacks.math.columbia.edu/tag/065F)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Pretriangulated
open DCAG.TorAmplitude
open scoped TensorProduct ChangeOfRings

namespace PseudoCoherence

attribute [local instance] HasDerivedCategory.standard

section Datum

universe u v

/-- The functor from complexes to the derived category obtained by tensoring each term on the
right with `M` and then localizing at quasi-isomorphisms. -/
public noncomputable abbrev tensorRightComplexToDerived {R : Type u} [CommRing R]
    (M : ModuleCat.{v} R) :
    CochainComplex (ModuleCat.{v} R) ℤ ⥤ DerivedCategory (ModuleCat.{v} R) :=
  (tensorModuleRight M).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q

/-- A derived tensor product on `D(R)`: a bifunctor whose restriction to a module in degree zero
is the total left derived functor of termwise tensor product, together with the comparison
morphisms that identify it as such, and the shift and triangulated structures on those
restrictions. -/
public structure DerivedTensoringDatum (R : Type u) [CommRing R] where
  /-- The bifunctor `(K, L) ↦ K ⊗ᴸ[R] L`. -/
  tensor :
    DerivedCategory (ModuleCat.{v} R) ⥤
      DerivedCategory (ModuleCat.{v} R) ⥤ DerivedCategory (ModuleCat.{v} R)
  /-- The comparison from tensoring after localization to termwise tensor product followed by
  localization. -/
  comparison : ∀ M : ModuleCat.{v} R,
    DerivedCategory.Q ⋙
        tensor.flip.obj ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M) ⟶
      tensorRightComplexToDerived M
  /-- Tensoring with `M[0]`, together with `comparison M`, is the total left derived functor of
  termwise tensoring with `M`. -/
  isLeftDerived : ∀ M : ModuleCat.{v} R,
    (tensor.flip.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M)).IsLeftDerivedFunctor
      (comparison M) (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
  /-- Tensoring on the right with a module in degree zero commutes with shifts. -/
  commShift : ∀ M : ModuleCat.{v} R,
    (tensor.flip.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M)).CommShift ℤ
  /-- Tensoring on the right with a module in degree zero preserves distinguished triangles. -/
  triangulated : ∀ M : ModuleCat.{v} R, letI := commShift M;
    (tensor.flip.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M)).IsTriangulated

/-- A derived tensor product for which the comparison with termwise tensor product is an
isomorphism on K-flat complexes; this is the computation rule that lets it be evaluated on a
K-flat resolution. -/
public structure KFlatDerivedTensoringDatum (R : Type u) [CommRing R]
    extends DerivedTensoringDatum.{u, max u v} R where
  /-- On a K-flat complex, the comparison with ordinary tensor product is an isomorphism. -/
  comparison_isIso_of_kFlat : ∀ (M : ModuleCat.{max u v} R)
      (P : CochainComplex (ModuleCat.{max u v} R) ℤ), P.KFlat →
        IsIso ((comparison M).app P)

end Datum

end PseudoCoherence
