/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/MeromorphicSheafComparison/GenericStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasis
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Regular.SMul
public import SchemeTheory.Divisors.Meromorphic.AffineSections

/-!
# The generic point lies in every nonempty open

In an irreducible scheme the generic point lies in every nonempty open.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}}

/-- The generic point of an irreducible space lies in every nonempty open set. -/
theorem genericPoint_mem_of_nonempty [IrreducibleSpace X] (U : X.Opens) [Nonempty U] :
    genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)

end DCAG.Divisors
