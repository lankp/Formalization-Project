/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/InternalHomOfDualizable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.InternalHomEvaluationBijection
public import Preliminaries.Categories.Monoidal.Rigid

/-!
# A monoidal functor preserves internal Homs out of a dualizable object

Let `C` be a monoidal category and `K` an object of `C`. An **internal Hom** from `K` to `L` is
an object `I` together with an evaluation `e : I ⊗ K ⟶ L` through which every morphism
`T ⊗ K ⟶ L` factors uniquely as `g ▷ K ≫ e`, that is,
`∀ T, Function.Bijective fun g : T ⟶ I => g ▷ K ≫ e`. This is the hypothesis shape of
`Preliminaries.Categories.Monoidal.InternalHomEvaluationBijection`, whose uniqueness statement
`CategoryTheory.MonoidalCategory.exists_iso_whiskerRight_comp_of_tensorHomBijective` is reused
here. No closed structure on `C` is assumed: the notion is the universal property alone.

Mathlib's `CategoryTheory.MonoidalClosed` is not used because it does not fit the consumer.
Its `ihom K` is right adjoint to `K ⊗ -`, with `K` on the left, and it is a structure on the
whole category, while the derived internal Hom of a ringed site in this development is the
bifunctor `AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor` together with the pointwise
bijection `AlgebraicGeometry.RingedSite.derivedCurryHomEquiv` of Stacks 08J8,
`(A ⟶ R𝓗om(K, L)) ≃ (A ⊗ K ⟶ L)`, with `K` on the right; no `MonoidalClosed` instance on a
derived category exists. The bijectivity hypothesis is the `Prop`-valued form of Mathlib's
`CategoryTheory.Functor.RepresentableBy` for the functor `T ↦ (T ⊗ K ⟶ L)`, with the
representing bijection given by composition with `e`; it is exactly what that bijection
and its naturality in the source variable supply.

If `K` has a right dual `K'` (an exact pairing `K ⊣ K'`), every internal Hom from `K` to `L` is
`L ⊗ K'` with its standard evaluation, and a monoidal functor `P : C ⥤ D` carries it to an
internal Hom from `P K` to `P L`, the evaluation being `μ ≫ P e`. Consequently any morphism
`φ : P I ⟶ J` into an internal Hom `(J, e')` of `D` with `φ ▷ P K ≫ e' = μ ≫ P e` is an
isomorphism.

This is the formal core of the statement that the canonical map
`P R𝓗om(K, L) ⟶ R𝓗om(P K, P L)` of Stacks 08JF is an isomorphism when `K` is dualizable —
the case of a perfect object `K` (Stacks 0FPV) — for a functor `P` which is monoidal for the
derived tensor products: that map is, by its construction, the morphism compatible with the two
evaluations.

## Main results

* `CategoryTheory.MonoidalCategory.isIso_of_whiskerRight_comp_of_tensorHomBijective`: a
  morphism between two internal Homs compatible with their evaluations is an isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **A morphism between two internal Homs compatible with their evaluations is an
isomorphism.** -/
theorem isIso_of_whiskerRight_comp_of_tensorHomBijective {K L I I' : C}
    {e : I ⊗ K ⟶ L} {e' : I' ⊗ K ⟶ L}
    (h : ∀ T : C, Function.Bijective fun g : T ⟶ I => g ▷ K ≫ e)
    (h' : ∀ T : C, Function.Bijective fun g : T ⟶ I' => g ▷ K ≫ e')
    (f : I ⟶ I') (hf : f ▷ K ≫ e' = e) : IsIso f := by
  obtain ⟨θ, hθ⟩ := exists_iso_whiskerRight_comp_of_tensorHomBijective e e' h h'
  have : f = θ.hom := (h' I).injective (hf.trans hθ.symm)
  rw [this]
  infer_instance

end CategoryTheory.MonoidalCategory
