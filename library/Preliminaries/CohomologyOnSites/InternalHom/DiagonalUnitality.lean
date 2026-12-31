/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DiagonalUnitality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Preliminaries.CohomologyOnSites.InternalHom.Bifunctor
public import Preliminaries.CohomologyOnSites.InternalHom.DiagonalMorphism
public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.TensorUnitFactor
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparisonSections
public import Preliminaries.CohomologyOnSites.TensorComplex.UnitRightFactorCollapse
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget

/-!
# The diagonal morphism at the structure sheaf

Let `(C, O)` be a ringed site and `A` a complex of `O`-modules. The composition
`A ⟶ SheafHom(O[0], Tot(A ⊗ O[0])) ≅ Tot(A ⊗ O[0])` of the diagonal morphism with the evaluation at
`1` is the inverse of the isomorphism `Tot(A ⊗ O[0]) ≅ A`.

## Main definitions

* `AlgebraicGeometry.RingedSite.diagonalTensorUnit`: the composition.

## Main results

* `AlgebraicGeometry.RingedSite.diagonalTensorUnit_apply`: it sends `x` to `x ⊗ 1`.
* `AlgebraicGeometry.RingedSite.diagonalTensorUnit_eq`: it is the inverse of `Tot(A ⊗ O[0]) ≅ A`.

## References

* [Stacks Project, Tag 0A93](https://stacks.math.columbia.edu/tag/0A93)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})
  {A : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- The morphism `A ⟶ Tot(A ⊗ O[0])` given by the diagonal morphism
`A ⟶ SheafHom(O[0], Tot(A ⊗ O[0]))` and the evaluation at `1`. -/
def diagonalTensorUnit :
    A ⟶ tensorTotal X A (structureSheafComplex X) :=
  diagonalMap X A (structureSheafComplex X) ≫
    structureSheafHomEvaluation X (tensorTotal X A (structureSheafComplex X))

/-- The morphism `A ⟶ Tot(A ⊗ O[0])` sends `x` to `x ⊗ 1`. -/
lemma diagonalTensorUnit_apply [HasWeakSheafify X.J AddCommGrpCat.{u}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] (n : ℤ) (W : X.C)
    (x : (A.X n).val.obj (op W)) :
    ((diagonalTensorUnit X (A := A)).f n).val.app (op W) x =
      tensorTotalSectionAt X A (structureSheafComplex X) W n 0 n (add_zero n) x
        (structureSheafOne X W) :=
  ((comp_val_app_apply _ _ (op W) x).trans (structureSheafHomEvaluation_apply X
    (tensorTotal X A (structureSheafComplex X)) n W _)).trans
      (diagonalMap_applyHomSection X A (structureSheafComplex X) W n 0 n (zero_add n) x
        (structureSheafOne X W))

variable [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The morphism `A ⟶ Tot(A ⊗ O[0])` is the inverse of the isomorphism `Tot(A ⊗ O[0]) ≅ A`. -/
theorem diagonalTensorUnit_eq :
    diagonalTensorUnit X (A := A) = (structureSheafComplexTensorRightIso X A).inv ≫
      (tensorTotalIsoTensorComplex X A (structureSheafComplex X)).inv := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ sheafOfModules_hom_ext_apply fun ⟨W⟩ x ↦ ?_
  rw [diagonalTensorUnit_apply]
  refine ((comp_val_app_apply _ _ (op W) x).trans ((congrArg _
    (rightUnitor_inv_f_val_app X A n W x)).trans ?_)).symm
  exact tensorTotalIsoTensorComplex_inv_tensorComplexSection X A (structureSheafComplex X) W
    n 0 n (add_zero n) x (structureSheafOne X W)

/-- The morphism `A ⟶ Tot(A ⊗ O[0])` is an isomorphism. -/
instance isIso_diagonalTensorUnit : IsIso (diagonalTensorUnit X (A := A)) := by
  rw [diagonalTensorUnit_eq]
  infer_instance

end AlgebraicGeometry.RingedSite

end
