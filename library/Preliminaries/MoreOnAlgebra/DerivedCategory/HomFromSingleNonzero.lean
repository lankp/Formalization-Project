/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/HomFromSingleNonzero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Morphisms from an object in one degree given by cocycles

Let `D` be a complex in an abelian category and `M` an object. A morphism `v` from `M` to the
cocycles of `D` in degree `j` gives a morphism `M[-j] ⟶ D` in the derived category. If the composite
of `v` with the projection to `H^j(D)` is not zero, then neither is this morphism.

## Main definitions

* `DerivedCategory.homFromSingleOfCycles`: the morphism `M[-j] ⟶ D`.

## Main results

* `DerivedCategory.homologyMap_eq_zero_of_Q_map_eq_zero`: a morphism of complexes that is zero in
  the derived category is zero on cohomology.
* `DerivedCategory.homFromSingleOfCycles_ne_zero`: the statement above.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open HomologicalComplex

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A morphism of complexes that is zero in the derived category is zero on cohomology. -/
theorem homologyMap_eq_zero_of_Q_map_eq_zero {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ)
    (hf : Q.map f = 0) : homologyMap f n = 0 := by
  have h := homologyFunctorFactors_hom_naturality f n
  rw [hf, Functor.map_zero, zero_comp] at h
  exact (cancel_epi ((homologyFunctorFactors C n).hom.app K)).1 (h.symm.trans comp_zero.symm)

variable {D : CochainComplex C ℤ} {M : C} {j : ℤ} (v : M ⟶ D.cycles j)

/-- The morphism of complexes from `M` in degree `j` to `D` given by a morphism from `M` to the
cocycles of `D` in degree `j`. -/
def cochainHomFromSingleOfCycles :
    (single C (ComplexShape.up ℤ) j).obj M ⟶ D :=
  mkHomFromSingle (v ≫ D.iCycles j) (fun _ _ ↦ by simp)

omit [HasDerivedCategory C] in
/-- In degree `j` the morphism of complexes given by `v` is the composite of `v` with the inclusion
of the cocycles. -/
@[simp]
theorem cochainHomFromSingleOfCycles_f :
    (cochainHomFromSingleOfCycles v).f j =
      (singleObjXSelf (ComplexShape.up ℤ) j M).hom ≫ v ≫ D.iCycles j := by
  simp [cochainHomFromSingleOfCycles]

/-- The morphism `M[-j] ⟶ D` in the derived category given by a morphism from `M` to the cocycles of
`D` in degree `j`. -/
def homFromSingleOfCycles : (singleFunctor C j).obj M ⟶ Q.obj D :=
  Q.map (cochainHomFromSingleOfCycles v)

omit [HasDerivedCategory C] in
/-- On `H^j` the morphism of complexes given by `v` is the composite of `v` with the projection from
the cocycles to the cohomology. -/
theorem singleObjHomologySelfIso_inv_comp_homologyMap :
    (singleObjHomologySelfIso (ComplexShape.up ℤ) j M).inv ≫
        homologyMap (cochainHomFromSingleOfCycles v) j =
      v ≫ D.homologyπ j := by
  have key : (singleObjCyclesSelfIso (ComplexShape.up ℤ) j M).inv ≫
      cyclesMap (cochainHomFromSingleOfCycles v) j = v := by
    rw [← cancel_mono (D.iCycles j), assoc, cyclesMap_i,
      singleObjCyclesSelfIso_inv_iCycles_assoc, cochainHomFromSingleOfCycles_f,
      Iso.inv_hom_id_assoc]
  rw [← singleObjCyclesSelfIso_inv_homologyπ, assoc, homologyπ_naturality, ← assoc, key]

/-- If the composite of `v` with the projection to `H^j(D)` is not zero, then the morphism
`M[-j] ⟶ D` is not zero in the derived category. -/
theorem homFromSingleOfCycles_ne_zero (hv : v ≫ D.homologyπ j ≠ 0) :
    homFromSingleOfCycles v ≠ 0 := by
  intro h
  refine hv ?_
  rw [← singleObjHomologySelfIso_inv_comp_homologyMap v,
    homologyMap_eq_zero_of_Q_map_eq_zero _ j h, comp_zero]

end DerivedCategory
