/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/PerfectDirectImageChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.TensorOfStrictlyPerfectComplexes
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# The unit constraint of the tensor product of sheaves of modules is natural

## Main results

* `DCAG.SheafOfModules.Tensor.sheafTensorUnitIsoLeft_naturality`: the isomorphism `𝒪 ⊗ M ≅ M` is
  natural in `M`

## References

* [Stacks Project, Tag 03EK](https://stacks.math.columbia.edu/tag/03EK)
-/

public section

open CategoryTheory MonoidalCategory

universe w v u

namespace DCAG.SheafOfModules.Tensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The isomorphism `𝒪 ⊗ M ≅ M` is natural in the sheaf of modules `M`. -/
theorem sheafTensorUnitIsoLeft_naturality {M M' : SheafOfModules.{w} (ringSheaf R)} (f : M ⟶ M') :
    ((sheafTensor R).obj (SheafOfModules.unit (ringSheaf R))).map f ≫
        (sheafTensorUnitIsoLeft R M').hom =
      (sheafTensorUnitIsoLeft R M).hom ≫ f := by
  let F := sheafification R
  let ε := (sheafificationForgetAdjunction R).counit
  have h : F.map (𝟙_ _ ◁ f.val) ≫ F.map (λ_ M'.val).hom = F.map (λ_ M.val).hom ≫ F.map f.val := by
    rw [← F.map_comp, ← F.map_comp, MonoidalCategory.leftUnitor_naturality]
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ ε.app M') h).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (F.map (λ_ M.val).hom ≫ ·) (ε.naturality f)).trans
      (Category.assoc _ _ _).symm

end DCAG.SheafOfModules.Tensor

end
