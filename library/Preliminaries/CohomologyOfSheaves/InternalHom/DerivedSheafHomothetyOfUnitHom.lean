/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedSheafHomothetyOfUnitHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.InternalHomUnitHomothety
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSheafHomothetyCriteria

/-!
# Objects whose derived endomorphisms are the structure sheaf

Let `K` be an object of the derived category of a ringed space `(X, 𝒪_X)`. If `R𝓗om(K, K)` is
isomorphic to `𝒪_X` by any isomorphism, then the homothety `𝒪_X ⟶ R𝓗om(K, K)` is an isomorphism.

## Main results

* `DCAG.SheafOfModules.isIso_derivedSheafHomothety_of_iso_tensorUnit`: the statement above.
* `DCAG.SheafOfModules.isIso_derivedSheafHomCounit_of_iso_tensorUnit`: the consequence for the
  evaluation morphism.

## References

* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
* [Stacks Project, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
* [Stacks Project, Tag 0ATP](https://stacks.math.columbia.edu/tag/0ATP)
* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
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

/-! ### The homothety from an object computation -/

/-- If `R𝓗om(K, K)` is isomorphic to `𝒪_X`, then the homothety of `K` is an isomorphism. -/
theorem isIso_derivedSheafHomothety_of_iso_tensorUnit
    (K : DerivedCategory (StructureSheafModules Rc))
    (ψ : letI := derivedMonoidalStructure Rc
      ((derivedSheafHom Rc).obj (op K)).obj K ≅
        𝟙_ (DerivedCategory (StructureSheafModules Rc))) :
    IsIso (derivedSheafHomothety Rc K) := by
  let := derivedMonoidalStructure Rc
  exact MonoidalCategory.isIso_of_whiskerRight_comp_eq_leftUnitor_of_iso_tensorUnit
    (derivedSheafHomCounit Rc K K) (tensorHomBijective_derivedSheafHomCounit Rc K K)
    (whiskerRight_derivedSheafHomothety_comp Rc K) ψ

/-- If `R𝓗om(K, K)` is isomorphic to `𝒪_X`, then the map `b ↦ b ▷ K ≫ λ_K` from morphisms `Z ⟶ 𝒪_X`
to morphisms `Z ⊗^L K ⟶ K` is bijective for every object `Z`. -/
theorem tensorHomBijective_tensorUnit_of_iso_tensorUnit
    (K : DerivedCategory (StructureSheafModules Rc))
    (ψ : letI := derivedMonoidalStructure Rc
      ((derivedSheafHom Rc).obj (op K)).obj K ≅
        𝟙_ (DerivedCategory (StructureSheafModules Rc))) :
    letI := derivedMonoidalStructure Rc
    ∀ Z : DerivedCategory (StructureSheafModules Rc),
      Function.Bijective fun b : Z ⟶ 𝟙_ (DerivedCategory (StructureSheafModules Rc)) ↦
        b ▷ K ≫ (λ_ K).hom :=
  (isIso_derivedSheafHomothety_iff_tensorHomBijective_tensorUnit Rc K).1
    (isIso_derivedSheafHomothety_of_iso_tensorUnit Rc K ψ)

/-! ### The evaluation morphism from an object computation -/

/-- Let `K ⊗^L L ≅ M` with an invertible object `L`. If `R𝓗om(K, K)` is isomorphic to `𝒪_X`, then
the evaluation `R𝓗om(K, M) ⊗^L K ⟶ M` is an isomorphism. -/
theorem isIso_derivedSheafHomCounit_of_iso_tensorUnit
    (K M : DerivedCategory (StructureSheafModules Rc))
    {L : DerivedCategory (StructureSheafModules Rc)}
    (hL : letI := derivedMonoidalStructure Rc; MonoidalCategory.IsInvertible L)
    (u : letI := derivedMonoidalStructure Rc; K ⊗ L ≅ M)
    (ψ : letI := derivedMonoidalStructure Rc
      ((derivedSheafHom Rc).obj (op K)).obj K ≅
        𝟙_ (DerivedCategory (StructureSheafModules Rc))) :
    IsIso (derivedSheafHomCounit Rc K M) :=
  isIso_derivedSheafHomCounit_of_isIso_derivedSheafHomothety Rc K M hL u
    (isIso_derivedSheafHomothety_of_iso_tensorUnit Rc K ψ)

end DCAG.SheafOfModules

end
