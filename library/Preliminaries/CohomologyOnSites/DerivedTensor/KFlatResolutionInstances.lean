/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/KFlatResolutionInstances.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.KFlatInBothVariables
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorLocalization

/-!
# K-flat resolutions on a ringed site, as instances

Every complex of modules over a sheaf of commutative rings on a site receives a quasi-isomorphism
from a complex that is K-flat in both variables of the tensor product. So the derived category is
the localization of the K-flat complexes at the quasi-isomorphisms.

## Main results

* `DCAG.DerivedTensor.RingedSite.kFlatLocalizer_hasLeftResolutions`: the K-flat resolutions.
* `DCAG.DerivedTensor.RingedSite.kFlatLocalizerLeft_hasLeftResolutions`: the left K-flat
  resolutions.

## References

* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace DCAG.DerivedTensor.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w})
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj M).Additive]
  [∀ (K L : CochainComplex
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} R)) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R) (ComplexShape.up ℤ)]

/-- Every complex of `O`-modules receives a quasi-isomorphism from a K-flat one. -/
instance kFlatLocalizer_hasLeftResolutions :
    (CochainComplex.KFlatBifunctor.kFlatLocalizer
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R)).HasLeftResolutions :=
  CochainComplex.KFlatBifunctor.kFlatLocalizer_hasLeftResolutions _ fun G ↦ by
    obtain ⟨P, f, hP, -, hf, -⟩ :=
      DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution R G
    exact ⟨P, f, hP, hf⟩

/-- Every complex of `O`-modules receives a quasi-isomorphism from a left K-flat one. -/
instance kFlatLocalizerLeft_hasLeftResolutions :
    (CochainComplex.KFlatBifunctor.kFlatLocalizerLeft
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R)).HasLeftResolutions :=
  CochainComplex.KFlatBifunctor.kFlatLocalizerLeft_hasLeftResolutions _ fun G ↦ by
    obtain ⟨P, f, hP, -, hf, -⟩ :=
      DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution R G
    exact ⟨P, f, kFlatLeft_of_kFlat R hP, hf⟩

end DCAG.DerivedTensor.RingedSite

end
