/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedSheafHomothetyCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSheafHomCounitTransport
import Preliminaries.Tags.StacksAttribute

/-!
# Checking the derived homothety at another internal hom

Let `(X, 𝒪_X)` be a ringed space and let `K` be an object of `D(𝒪_X)`. The *homothety* of `K`,

`𝒪_X[0] ⟶ R𝓗om_{𝒪_X}(K, K)`,

is `DCAG.SheafOfModules.derivedSheafHomothety`, and by
`DCAG.SheafOfModules.isIso_derivedSheafHomCounit_of_isIso_derivedSheafHomothety` its
invertibility is what the evaluation hypothesis `hev` of [Stacks, Tag 0ATP] reduces to at a pair
of objects differing by an invertible object.

That reduction leaves the homothety tied to the particular object `R𝓗om_{𝒪_X}(K, K)` that
[Stacks, Tag 08DI] constructs. This file cuts the tie. Both the homothety and the evaluation
morphism are determined by the *universal property* — `R𝓗om_{𝒪_X}(K, M)` is an internal hom
from `K` to `M` through the evaluation morphism,
`DCAG.SheafOfModules.tensorHomBijective_derivedSheafHomCounit` — so each may be checked at
any other object carrying an internal-hom structure for the same pair, by
`CategoryTheory.MonoidalCategory.isIso_iff_of_tensorHomBijective` and
`CategoryTheory.MonoidalCategory.isIso_iff_of_whiskerRight_comp_eq_leftUnitor`.

This is the form in which an affine-local input can be supplied. Over a Noetherian ring `A` the
derived hom `R𝐻om_A(ω, ω')` of two dualizing complexes is an internal hom through the evaluation
morphism `Dualizing.evaluationTensorMap`
(`Dualizing.tensorHomBijective_evaluationTensorMap`) and that evaluation morphism is invertible
(`Dualizing.isIso_evaluationTensorMap_of_isDualizingComplex`). What the results below say is
that *any* such datum transported to `D(𝒪_{Spec A})` closes the affine case of `hev`, with no
further reference to `R𝓗om_{𝒪_X}` and with nothing more owed about pairs, invertible objects or
homotheties.

## Main results

* `DCAG.SheafOfModules.isIso_derivedSheafHomothety_iff_tensorHomBijective_tensorUnit` — the
  homothety of `K` is invertible exactly when `𝒪_X[0]` is itself an internal hom from `K` to `K`
  through the left unitor, that is, exactly when
  `(Z ⟶ 𝒪_X[0]) → (Z ⊗^L_{𝒪_X} K ⟶ K)`, `b ↦ b ▷ K ≫ λ_`, is bijective for every `Z`.

## Implementation notes

Nothing here is specific to `D(𝒪_X)`: each statement is the corresponding statement of
`library/Preliminaries/Categories/Monoidal/InternalHomEvaluationBijection.lean` with the
internal-hom
hypothesis for the canonical side discharged by
`DCAG.SheafOfModules.tensorHomBijective_derivedSheafHomCounit` and, for the homothety, the
defining equation discharged by
`DCAG.SheafOfModules.whiskerRight_derivedSheafHomothety_comp`. The monoidal structure is
`DCAG.SheafOfModules.derivedMonoidalStructure`, whose tensor product is the derived tensor
product of [Stacks, Tag 06YU] and whose unit is the structure sheaf in degree zero, so `𝟙_` is
`𝒪_X[0]` with nothing interposed; the invertible-object transport also needs the braiding
`DCAG.SheafOfModules.derivedSymmetricStructure` of [Stacks, Tag 0FPT].

## References

* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
* [Stacks Project, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
* [Stacks Project, Tag 0ATP](https://stacks.math.columbia.edu/tag/0ATP)
* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

/-! ### The homothety as a statement about morphism groups -/

/-- **The homothety of `K` is invertible exactly when `𝒪_X[0]` is an internal hom from `K` to
`K` through the left unitor**, that is, exactly when

`(Z ⟶ 𝒪_X[0]) → (Z ⊗^L_{𝒪_X} K ⟶ K)`, `b ↦ b ▷ K ≫ λ_ K`

is a bijection for every object `Z` of `D(𝒪_X)`.

The unit carries the homothety `𝟙` at the left unitor, so this is the comparison of two
internal homs for `(K, K)` again, one of them `𝒪_X[0]` itself. It turns invertibility of a
morphism into a statement about morphism groups, which is the form a computation at an affine
scheme can address. -/
theorem isIso_derivedSheafHomothety_iff_tensorHomBijective_tensorUnit
    (K : DerivedCategory (StructureSheafModules Rc)) :
    letI := derivedMonoidalStructure Rc
    IsIso (derivedSheafHomothety Rc K) ↔
      ∀ Z : DerivedCategory (StructureSheafModules Rc),
        Function.Bijective fun b : Z ⟶ 𝟙_ (DerivedCategory (StructureSheafModules Rc)) =>
          b ▷ K ≫ (λ_ K).hom := by
  let := derivedMonoidalStructure Rc
  exact MonoidalCategory.isIso_iff_tensorHomBijective_tensorUnit
    (derivedSheafHomCounit Rc K K) (tensorHomBijective_derivedSheafHomCounit Rc K K)
    (whiskerRight_derivedSheafHomothety_comp Rc K)

end DCAG.SheafOfModules

end
