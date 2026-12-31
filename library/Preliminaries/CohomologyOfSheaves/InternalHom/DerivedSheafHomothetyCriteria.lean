/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedSheafHomothetyCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSheafHomCounitTransport

/-!
# A criterion for the homothety to be an isomorphism

## Main results

* `DCAG.SheafOfModules.isIso_derivedSheafHomothety_iff_tensorHomBijective_tensorUnit`: the homothety
  `𝒪_X ⟶ R𝓗om(K, K)` of an object `K` of `D(𝒪_X)` is an isomorphism if and only if `𝒪_X` is an
  internal Hom of `K` and `K` by the left unitor.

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

/-- The homothety of `K` is an isomorphism if and only if for every object `Z` of `D(𝒪_X)` the map
`b ↦ b ▷ K ≫ λ_K` from morphisms `Z ⟶ 𝒪_X` to morphisms `Z ⊗^L K ⟶ K` is bijective. -/
theorem isIso_derivedSheafHomothety_iff_tensorHomBijective_tensorUnit
    (K : DerivedCategory (StructureSheafModules Rc)) :
    letI := derivedMonoidalStructure Rc
    IsIso (derivedSheafHomothety Rc K) ↔
      ∀ Z : DerivedCategory (StructureSheafModules Rc),
        Function.Bijective fun b : Z ⟶ 𝟙_ (DerivedCategory (StructureSheafModules Rc)) ↦
          b ▷ K ≫ (λ_ K).hom := by
  let := derivedMonoidalStructure Rc
  exact MonoidalCategory.isIso_iff_tensorHomBijective_tensorUnit
    (derivedSheafHomCounit Rc K K) (tensorHomBijective_derivedSheafHomCounit Rc K K)
    (whiskerRight_derivedSheafHomothety_comp Rc K)

end DCAG.SheafOfModules

end
