/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/MeromorphicSheafComparison/GenericStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Regular.SMul
public import SchemeTheory.Divisors.AssociatedPoints.AffineLocalization

/-!
# The generic stalk of a quasi-coherent module is a localization of any other stalk

Let `X` be an integral scheme with generic point `η` and let `F` be a quasi-coherent
`𝒪_X`-module. For a point `x` of `X` the specialization map `F_x → F_η` exhibits `F_η` as the
localization of `F_x` at the nonzerodivisors of the local ring `𝒪_{X, x}`; equivalently, as
`F_x ⊗_{𝒪_{X, x}} R(X)`.

## References

* [Stacks Project, Tag 01X5](https://stacks.math.columbia.edu/tag/01X5)
* [Stacks Project, Tag 02OW](https://stacks.math.columbia.edu/tag/02OW)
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
