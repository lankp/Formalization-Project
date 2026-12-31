/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import TopicsForDerivedCategoriesInGeometry.Perfectness.RegularCriterion
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.Basic

/-!
# The singularity category of a regular algebraic space

The singularity category `D_sg(X)` of a Noetherian algebraic space `X` is trivial, that is, all its
objects are zero, if and only if `X` is regular.

## Main results

* `DCAG.SingularityCategory.isZero_toDsg_obj_iff`: an object of `D^b_coh(X)` is zero in
  `D_sg(X)` if and only if it is perfect.
* `DCAG.SingularityCategory.isRegularSpace_iff_forall_isZero_dsg`: the statement above.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Section 1.
* [GL26b, Lemma 5.6].
* [Stacks] The Stacks Project, Tag 05RK.

## Tags

singularity category, regular algebraic space, perfect complex
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open scoped ZeroObject

namespace DCAG.SingularityCategory

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- An object of `D^b_coh(X)` is zero in `D_sg(X)` if and only if it is perfect (Stacks, Tag 05RK,
the case `P = Perf(X)` of `CategoryTheory.ObjectProperty.isZero_trW_Q_obj_iff`; AxiomMath's
`kernel_iff_exists_isoClosure_biprod_and_isLeast_kernel`). -/
theorem isZero_toDsg_obj_iff (A : (DbCoh X).FullSubcategory) :
    IsZero ((toDsg X).obj A) ↔ Perf X A.obj := by
  refine ((ObjectProperty.kernel_iff_exists_isoClosure_biprod_and_isLeast_kernel (perfDbCoh X)
    (toDsg X)).1 A).trans ⟨fun ⟨A', h⟩ ↦ ?_, fun h ↦ ⟨0, ?_⟩⟩
  · rw [ObjectProperty.isoClosure_eq_self] at h
    exact (perfDbCoh X).prop_of_retract (BinaryBiproduct.bicone A A').retract_left h
  · exact ⟨A, h, ⟨(isoBiprodZero (isZero_zero _)).symm⟩⟩

/-- **A Noetherian algebraic space is regular if and only if its singularity category is trivial**
([GL26b, Lemma 5.6]). -/
theorem isRegularSpace_iff_forall_isZero_dsg
    (hX : IsNoetherianSpace X) : IsRegularSpace X ↔ ∀ A : Dsg X, IsZero A := by
  refine ⟨fun h A ↦ ?_, fun h ↦ Perfectness.isRegularSpace_of_dbCoh_le_perf hX fun A hA ↦
    (isZero_toDsg_obj_iff ⟨A, hA⟩).1 (h _)⟩
  have := Localization.essSurj (toDsg X) (perfDbCoh X).trW
  exact ((isZero_toDsg_obj_iff _).2 (Perfectness.dbCoh_le_perf_of_isRegularSpace hX.1 h _
    ((toDsg X).objPreimage A).property)).of_iso ((toDsg X).objObjPreimageIso A).symm

end DCAG.SingularityCategory
