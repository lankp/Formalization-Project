/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import SchemeTheory.DeRhamCohomology.DeRham.Complex.RelativeDifferentialForms

/-!
# The form $db_1 \wedge \dots \wedge db_d$

## Main definitions

* `AlgebraicGeometry.Scheme.formWedge`: the section $db_1 \wedge \dots \wedge db_d$ of the sheaf of
  differential forms.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite
open scoped KaehlerDifferential

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) (d : ℕ)

/-- The section `d b₁ ∧ ⋯ ∧ d b_d` of the sheaf of differential forms of degree `d` given by
functions `b₁, …, b_d`. -/
noncomputable def formWedge (U : Z.Opens) (b : Fin d → Γ(Z, U)) :
    Γ(f.relativeDifferentialForms (d : ℤ), U) :=
  (Hom.relativeDifferentialFormsAlgebra f).toPresheafGradedAlgebra.homogeneousProd (op U) d
    fun j ↦ (Modules.exteriorGenerator f.relativeDifferentials).val.app (op U)
      ((Hom.universalRelativeDerivation f).d (b j))

end AlgebraicGeometry.Scheme
