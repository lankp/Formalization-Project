/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/CoordinateBlowupFormsDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjOfPolynomialOneVariable
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace

/-!
# Projective space of dimension zero

## Main results

* `DCAG.DeRham.isIso_terminalFrom_projectiveSpaceAtUniverse_of_zero`: `Proj` of a graded polynomial
  ring in one variable is the spectrum of its ring of coefficients, and the spectrum of `ULift ℤ` is
  terminal.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.DeRham

variable (R : Type u) [CommRing R] (m n : ℕ)

section OneCoordinate

open MvPolynomial
/-- `Proj` of a graded polynomial ring in one variable is the spectrum of its ring of coefficients,
and the spectrum of `ULift ℤ` is terminal. -/
theorem isIso_terminalFrom_projectiveSpaceAtUniverse_of_zero :
    IsIso (terminal.from (AlgebraicGeometry.projectiveSpaceAtUniverse.{u} 0)) := by
  have hspec : IsIso (terminal.from (Spec (.of (ULift.{u} ℤ)))) :=
    isIso_of_isTerminal specULiftZIsTerminal terminalIsTerminal _
  have e : AlgebraicGeometry.projectiveSpaceAtUniverse.{u} 0 ≅ Spec (.of (ULift.{u} ℤ)) :=
    AlgebraicGeometry.ProjectiveSpace.oneVariableProjIsoSpec (ULift.{u} ℤ)
  have hcomp : terminal.from (AlgebraicGeometry.projectiveSpaceAtUniverse.{u} 0) =
      e.hom ≫ terminal.from (Spec (.of (ULift.{u} ℤ))) := terminal.hom_ext _ _
  rw [hcomp]
  infer_instance

end OneCoordinate

end DCAG.DeRham
