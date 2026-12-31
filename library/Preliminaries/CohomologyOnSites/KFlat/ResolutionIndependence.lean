/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/ResolutionIndependence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Mathlib.Algebra.Homology.QuasiIso
public import Preliminaries.CohomologyOfSheaves.KFlat.Defs
public import Preliminaries.ModulesOnSites.RingedSite
import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
import Preliminaries.CohomologyOnSites.KFlat.TensorPreservesQuasiIso
import Preliminaries.Tags.StacksAttribute

/-!
# Tensoring a quasi-isomorphism of K-flat complexes

## Main results

* `DCAG.SheafOfModules.quasiIso_tensorComplex_map_app_of_kFlat`: on a ringed site, a
  quasi-isomorphism of K-flat complexes stays one after tensoring with a complex.

## References

* [Stacks Project, Tag 06YT](https://stacks.math.columbia.edu/tag/06YT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace DCAG.SheafOfModules

variable (X : AlgebraicGeometry.RingedSite.{u, v, w})
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(Tensor.sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor X.O) (ComplexShape.up ℤ)]

/-- If `α` is a quasi-isomorphism of K-flat complexes, then so is `Tot(α ⊗ F)` for every complex
`F`. -/
@[stacks 06YT "left tensor factor, tensorComplex spelling"]
theorem quasiIso_tensorComplex_map_app_of_kFlat
    {P Q : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf X.O)) ℤ}
    (α : P ⟶ Q) (hα : QuasiIso α) (hP : IsKFlat X.O P) (hQ : IsKFlat X.O Q)
    (F : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf X.O)) ℤ) :
    QuasiIso (((Tensor.tensorComplex X.O).map α).app F) := by
  obtain ⟨M, r, hM, hr⟩ := exists_kFlat_quasiIso X F
  have := IsKFlat.quasiIso_tensorComplex_map_app X.O M hM α hα
  have := IsKFlat.quasiIso_tensorComplex_obj_map X.O Q hQ r hr
  have := IsKFlat.quasiIso_tensorComplex_obj_map X.O P hP r hr
  have : QuasiIso (((Tensor.tensorComplex X.O).obj P).map r ≫
      ((Tensor.tensorComplex X.O).map α).app F) := by
    rw [((Tensor.tensorComplex X.O).map α).naturality r]
    infer_instance
  exact (quasiIso_iff_comp_left (((Tensor.tensorComplex X.O).obj P).map r) _).1 this

end DCAG.SheafOfModules

end
