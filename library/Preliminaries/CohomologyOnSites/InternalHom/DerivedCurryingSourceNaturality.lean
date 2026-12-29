/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCurryingSourceNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurrySourceNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsSourceNaturality
import Preliminaries.Tags.StacksAttribute

/-! # The tensor–internal-Hom bijection as tensoring and evaluating

Let `(C, O)` be a ringed site. Stacks 08J8 asserts that the bijection

`(A ⟶ RSheafHom(B, Z)) ≃ (A ⊗^L_O B ⟶ Z)`

of `AlgebraicGeometry.RingedSite.derivedCurryHomEquiv` is functorial in the three objects. Its
naturality in the source variable is
`AlgebraicGeometry.RingedSite.derivedCurryHomEquiv_naturality_source`. Read at the identity of
`RSheafHom(B, Z)` it says that the morphism matched with `h : A ⟶ RSheafHom(B, Z)` is `h ⊗ 1`
followed by the evaluation `RSheafHom(B, Z) ⊗^L_O B ⟶ Z`; this file records that consequence.

## Main results

* `AlgebraicGeometry.RingedSite.derivedCurryHomEquiv_eq_tensor_evaluation`: the bijection of
  Stacks 08J8 is tensoring with the identity and then evaluating.

## References

* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 08J9](https://stacks.math.columbia.edu/tag/08J9)
* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.ModuleSections

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u,
    u} X.O))
      (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

/-- **The bijection of Stacks 08J8 is tensoring with the identity and then evaluating.** The
morphism `A ⊗^L_O B ⟶ Z` matched with `h : A ⟶ RSheafHom(B, Z)` is `h ⊗ 1` followed by the
evaluation `RSheafHom(B, Z) ⊗^L_O B ⟶ Z`. So the bijection is determined by its value at an
identity map.

This is `derivedCurryHomEquiv_naturality_source` read at the identity of `RSheafHom(B, Z)`. -/
theorem derivedCurryHomEquiv_eq_tensor_evaluation
    (A B Z : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (h : A ⟶ ((derivedSheafHomBifunctor X).obj (op B)).obj Z) :
    derivedCurryHomEquiv X A B Z h =
      ((DCAG.SheafOfModules.derivedTensorProductFunctor X).map h).app B ≫
        derivedCurryHomEquiv X (((derivedSheafHomBifunctor X).obj (op B)).obj Z) B Z (𝟙 _) := by
  have hn := derivedCurryHomEquiv_naturality_source X h
    (𝟙 (((derivedSheafHomBifunctor X).obj (op B)).obj Z))
  -- A rewrite or `exact` would have to unfold terms of this size to cancel the trailing `𝟙`;
  -- the congruence built by `convert` compares the two sides one argument at a time.
  convert hn using 2
  exact (Category.comp_id h).symm

end AlgebraicGeometry.RingedSite

end
