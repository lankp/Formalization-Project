/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomBicomplexCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Abelian.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Preliminaries.DerivedCategories.DerivedCategory.Opposite
public import Preliminaries.DerivedCategories.HomBicomplexExt
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The rows of the Hom bicomplex and their cohomology

Let `C` be an abelian category, let `K` and `I` be cochain complexes of `C`, and let
`B = CochainComplex.homBicomplex K I` be their Hom bicomplex, whose `(p, q)` term is
`Hom_C(K⁻ᵖ, Iᑫ)`. This file computes the cohomology of `B` in the two directions in the case
relevant to the two spectral sequences converging to `Ext` ([Stacks 07AA]), namely when `I` is an
injective resolution of an object `F` placed in degree `0`.

* **Rows.** The `p`-th row `B^{p,•} = Hom_C(K⁻ᵖ, I^•)` is the complex obtained by applying
  `Hom_C(K⁻ᵖ, -)` to `I`, and it is the Hom complex of `K⁻ᵖ` placed in degree `0` and `I`; its
  degree `q` cohomology is therefore `Extᑫ(K⁻ᵖ, F)`.
* **Columns.** The cohomology of `B` in the *first* direction is computed by the exactness of
  `Hom_C(-, Iᑫ)` for an injective `Iᑫ`: the degree `j` cohomology of `B` is the row
  `Hom_C(H⁻ʲ(K), I^•)`, so its degree `i` cohomology is `Extⁱ(H⁻ʲ(K), F)`.

The first is the first page of the termwise spectral sequence of [Stacks 07AA] and the second is
the second page of its hyper-Ext spectral sequence.

## Main definitions

* `CochainComplex.HomBicomplex.homComplexSingleIso`: the Hom complex out of an object placed in
  degree `0` is the complex obtained by applying the coyoneda functor of that object.

## Implementation notes

The identification of a row with a coyoneda row is `Iso.refl`: the Hom bicomplex is built by
`CategoryTheory.Functor.mapBifunctorHomologicalComplex`, whose rows are literally the complexes
obtained by applying the bifunctor in one variable. Stating it as a named isomorphism rather than
relying on the definitional equality at each use keeps the later statements readable.

The cohomology of the opposite complex is `CochainComplex.homologyOpNatIso`, the homology exchange
of `library/Preliminaries/DerivedCategories/DerivedCategory/Opposite.lean`: the degree `j`
cohomology of the
complex of `Cᵒᵖ` that `K` becomes is the opposite of `H⁻ʲ(K)`. Going through it is what keeps this
file free of the reindexing gymnastics of `ComplexShape.embeddingUpIntDownInt`.

The cohomology-to-`Ext` identifications are *additive equivalences* rather than isomorphisms of
`AddCommGrpCat`, exactly as the ones of
`library/Preliminaries/DerivedCategories/HomBicomplexExt.lean` they are built from: the Hom complex
is a
complex of `AddCommGrpCat.{v}` for `Category.{v} C`, while `Ext` groups in `D(C)` live in the
universe of the `Hom` groups of the derived category. No universe is identified with another.

## References

* [Stacks, Tag 06XR](https://stacks.math.columbia.edu/tag/06XR)
* [Stacks, Tag 07AA](https://stacks.math.columbia.edu/tag/07AA)
* [Stacks, Tag 0136](https://stacks.math.columbia.edu/tag/0136)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CochainComplex

namespace HomBicomplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **The Hom complex out of an object placed in degree `0`.** For `M : C` and a cochain complex
`I`, the Hom complex of the single complex `M` in degree `0` and `I` is the complex obtained by
applying `Hom_C(M, -)` to `I`: a cochain of degree `i` out of a single complex is the same thing
as a morphism `M ⟶ Iⁱ`, by `CochainComplex.HomComplex.Cochain.fromSingleEquiv`, and under that
identification the differential `δ` of the Hom complex becomes postcomposition with `I`'s
differential. -/
def homComplexSingleIso (M : C) (I : CochainComplex C ℤ) :
    ((CochainComplex.singleFunctor C 0).obj M).HomComplex I ≅
      ((preadditiveCoyoneda.obj (op M)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun i => (CochainComplex.HomComplex.Cochain.fromSingleEquiv (X := M) (K := I)
      (p := 0) (q := i) (n := i) (by omega)).toAddCommGrpIso) ?_
  rintro i _ rfl
  ext x
  obtain ⟨f, rfl⟩ := CochainComplex.HomComplex.Cochain.fromSingleMk_surjective x i (by omega)
  change (preadditiveYoneda.map (I.d i (i + 1))).app (op M)
      (CochainComplex.HomComplex.Cochain.fromSingleEquiv (X := M) (K := I)
        (p := 0) (q := i) (n := i) (by omega)
        (CochainComplex.HomComplex.Cochain.fromSingleMk (X := M) (K := I) f (by omega))) =
    CochainComplex.HomComplex.Cochain.fromSingleEquiv (X := M) (K := I)
      (p := 0) (q := i + 1) (n := i + 1) (by omega)
      (CochainComplex.HomComplex.δ i (i + 1)
        (CochainComplex.HomComplex.Cochain.fromSingleMk (X := M) (K := I) f (by omega)))
  simp only [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
  rw [CochainComplex.HomComplex.Cochain.δ_fromSingleMk (X := M) (K := I) f (by omega)
    (i + 1) (i + 1) (by omega)]
  change f ≫ I.d i (i + 1) = _
  rw [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]

end HomBicomplex

end CochainComplex

end
