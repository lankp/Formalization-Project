/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwoAffineCech/Family.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: split in two; reduced to the declarations that this library needs; names of
modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Scheme
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleComplex

/-!
# Covers by two affine opens
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.TwoAffineCech

/-- The index type of a covering by two opens. -/
abbrev Cover : Type u := ULift.{u} (Fin 2)

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  (U : Cover.{u} → X.Opens) (F : X.Modules)

/-- The degree-zero differential of the alternating Čech complex, as an `A`-linear map. -/
abbrev cechD :
    (DCAG.Cech.alternatingCechModuleComplex f U F).X 0 →ₗ[A]
      (DCAG.Cech.alternatingCechModuleComplex f U F).X 1 :=
  ((DCAG.Cech.alternatingCechModuleComplex f U F).d 0 1).hom

end DCAG.TwoAffineCech
