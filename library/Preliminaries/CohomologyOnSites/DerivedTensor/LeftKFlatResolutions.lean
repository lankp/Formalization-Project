/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/LeftKFlatResolutions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.CohomologyOnSites.DerivedTensor.KFlatResolutionInstances

/-!
# Left K-flat resolutions on a ringed site

## Main results

* `DCAG.DerivedTensor.RingedSite.exists_kFlatLeft_quasiIso`: every complex of `O`-modules receives
  a quasi-isomorphism from a left K-flat complex.
* `DCAG.DerivedTensor.RingedSite.kFlatQLeft_isLocalization`: the derived category is the
  localization of the left K-flat complexes at the quasi-isomorphisms.

## References

* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public section

universe u d

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules (Tensor.sheafTensor Tensor.ringSheaf)

namespace DCAG.DerivedTensor.RingedSite

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})
  [(Tensor.sheafTensor.{u, u, u, u, u} R).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} R).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} R)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor.{u, u, u, u, u} R)
      (ComplexShape.up ℤ)]

/-- Every complex of `O`-modules receives a quasi-isomorphism from a left K-flat complex. -/
theorem exists_kFlatLeft_quasiIso
    (G : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} R)) ℤ) :
    ∃ (P : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} R)) ℤ) (f : P ⟶ G),
      CochainComplex.KFlatBifunctor.KFlatLeft (Tensor.sheafTensor.{u, u, u, u, u} R) P ∧
      QuasiIso f := by
  obtain ⟨P, f, hP, -, hf, -⟩ := DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution R G
  exact ⟨P, f, kFlatLeft_of_kFlat R hP, hf⟩

/-- The derived category of `O`-modules is the localization of the left K-flat complexes at the
quasi-isomorphisms. -/
theorem kFlatQLeft_isLocalization
    [HasDerivedCategory.{d} (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} R))] :
    (CochainComplex.KFlatBifunctor.kFlatQLeft (Tensor.sheafTensor.{u, u, u, u, u} R)).IsLocalization
      (CochainComplex.KFlatBifunctor.kFlatQuasiIsoLeft (Tensor.sheafTensor.{u, u, u, u, u} R)) :=
  inferInstance

end DCAG.DerivedTensor.RingedSite

end
