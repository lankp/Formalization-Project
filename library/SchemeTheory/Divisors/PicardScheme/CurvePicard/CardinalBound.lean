/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/CardinalBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.UnitsNormalProper.Hartogs
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SetTheory.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.Meromorphic.TorsionSections
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.Divisors.Reflexive.HullExtension
public import SchemeTheory.Divisors.RegularSectionAssociatedPoints
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# The number of ideal sheaves on a scheme

A scheme `Y` has at most `2 ^ size Y` quasi-coherent ideal sheaves.

## Main results

* `AlgebraicGeometry.Scheme.mk_idealSheafData_le`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Cardinal

universe u

namespace AlgebraicGeometry.Scheme

/-- A scheme `Y` has at most `2 ^ size Y` quasi-coherent ideal sheaves. -/
theorem mk_idealSheafData_le (Y : Scheme.{u}) : #Y.IdealSheafData ≤ 2 ^ Y.size := by
  let φ : Y.IdealSheafData → Set (Σ U : Y.affineOpens, Γ(Y, U.1)) :=
    fun I ↦ {p | p.2 ∈ I.ideal p.1}
  have hφ : Function.Injective φ := by
    intro I J h
    ext U x
    exact Iff.of_eq (congrArg (fun S ↦ (⟨U, x⟩ : Σ U : Y.affineOpens, Γ(Y, U.1)) ∈ S) h)
  refine (Cardinal.mk_le_of_injective hφ).trans ?_
  rw [Cardinal.mk_set]
  refine Cardinal.power_le_power_left two_ne_zero ?_
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_mk_mul_iSup _).trans ?_
  calc #Y.affineOpens * (⨆ U : Y.affineOpens, #Γ(Y, U.1)) ≤ Y.size * Y.size :=
        mul_le_mul' Y.mk_affineOpens_le_size (ciSup_le' fun U ↦ Y.mk_sections_le_size U)
    _ = Y.size := Cardinal.mul_eq_self Y.aleph0_le_size

end AlgebraicGeometry.Scheme
