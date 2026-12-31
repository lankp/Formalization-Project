/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/TotalComplexRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.CohomologyOnSites.TensorComplex.Restriction
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparison
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization

/-!
# The restriction of `tensorTotal` to a localized ringed site

Let `(C, O)` be a ringed site, `U` an object of `C`, and let `A`, `B` be complexes of `O`-modules.
The isomorphism `Tot(A ⊗_O B)|_U ≅ Tot(A|_U ⊗_{O|_U} B|_U)` for the total tensor product
`AlgebraicGeometry.RingedSite.tensorTotal`.

## Main definitions

* `AlgebraicGeometry.RingedSite.tensorTotalOverIso`: the isomorphism.

## References

* [Stacks Project, Tag 04IX](https://stacks.math.columbia.edu/tag/04IX)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
* [Stacks Project, Tag 0ATN](https://stacks.math.columbia.edu/tag/0ATN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.SheafOfModules.Tensor

universe u

namespace AlgebraicGeometry.RingedSite

section

variable (X : RingedSite.{u, u, u}) (U : X.C)
  [HasWeakSheafify (X.J.over U) AddCommGrpCat.{u}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The functor `M ⊗_{O|_U} -` is additive on the localized ringed site. -/
instance additive_sheafTensor_obj_over
    [h : ∀ M : SheafOfModules.{u} (ringSheaf (X.O.over U)),
      ((sheafTensor.{u, u, u, u, u} (X.O.over U)).obj M).Additive]
    (M : SheafOfModules.{u} (ringSheaf (X.over U).O)) :
    ((sheafTensor.{u, u, u, u, u} (X.over U).O).obj M).Additive :=
  h M

/-- The total tensor product of two complexes exists on the localized ringed site. -/
instance hasMapBifunctor_sheafTensor_over [(sheafTensor.{u, u, u, u, u} (X.O.over U)).Additive]
    [∀ M : SheafOfModules.{u} (ringSheaf (X.O.over U)),
      ((sheafTensor.{u, u, u, u, u} (X.O.over U)).obj M).Additive]
    [h : ∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (ringSheaf (X.O.over U))) ℤ),
      HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor.{u, u, u, u, u} (X.O.over U))
        (ComplexShape.up ℤ)]
    (K₁ K₂ : CochainComplex (SheafOfModules.{u} (ringSheaf (X.over U).O)) ℤ) :
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor.{u, u, u, u, u} (X.over U).O)
      (ComplexShape.up ℤ) :=
  h K₁ K₂

end

variable (X : RingedSite.{u, u, u}) (U : X.C)
  [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (X.J.over U) AddCommGrpCat.{u}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ M : SheafOfModules.{u} (ringSheaf X.O), ((sheafTensor.{u, u, u, u, u} X.O).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor.{u, u, u, u, u} X.O) (ComplexShape.up ℤ)]
  [(sheafTensor.{u, u, u, u, u} (X.O.over U)).Additive]
  [∀ M : SheafOfModules.{u} (ringSheaf (X.O.over U)),
    ((sheafTensor.{u, u, u, u, u} (X.O.over U)).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (ringSheaf (X.O.over U))) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor.{u, u, u, u, u} (X.O.over U))
      (ComplexShape.up ℤ)]
  (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The isomorphism `Tot(A ⊗_O B)|_U ≅ Tot(A|_U ⊗_{O|_U} B|_U)`. -/
def tensorTotalOverIso :
    restrictComplex X (tensorTotal X A B) U ≅
      tensorTotal (X.over U) (restrictComplex X A U) (restrictComplex X B U) :=
  ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapHomologicalComplex
      (ComplexShape.up ℤ)).mapIso (tensorTotalIsoTensorComplex X A B) ≪≫
    tensorComplexOverIso X U A B ≪≫
    (tensorTotalIsoTensorComplex (X.over U) (restrictComplex X A U) (restrictComplex X B U)).symm

end AlgebraicGeometry.RingedSite

end
