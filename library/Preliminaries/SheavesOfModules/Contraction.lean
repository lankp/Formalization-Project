/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Koszul/Sheaf/Contraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Sectionwise
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseExteriorSymmetricAlgebra
public import Preliminaries.MoreOnAlgebra.Semilinear

/-!
# Contraction on the exterior powers indexed by the integers

Let `φ : E → R` be a linear form.

## Main definitions

* `Koszul.intPowD`: the Koszul differential `⋀^{n+1} E → ⋀^n E` for an integer `n`.

## Main results

* `Koszul.contraction_mem_intPiece`: contraction by `φ` lowers the degree by one.

## References

* [Stacks Project, Tag 0622](https://stacks.math.columbia.edu/tag/0622)
* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
-/

@[expose] public section

open scoped ExteriorAlgebra

namespace Koszul

universe u v u' v'

variable {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]

/-- Contraction by `φ` sends elements of degree `n + 1` to elements of degree `n`, for every integer
`n`. -/
theorem contraction_mem_intPiece (φ : Module.Dual R E) (n : ℤ) {x : ExteriorAlgebra R E}
    (hx : x ∈ ExteriorAlgebra.intPiece R E (n + 1)) :
    contraction φ x ∈ ExteriorAlgebra.intPiece R E n := by
  cases n with
  | ofNat k => exact contraction_mem φ k hx
  | negSucc k =>
    rw [ExteriorAlgebra.intPiece_eq_bot_of_neg R E (by lia), Submodule.mem_bot]
    cases k with
    | zero =>
      rw [show (Int.negSucc 0) + 1 = ((0 : ℕ) : ℤ) from by decide] at hx
      exact contraction_eq_zero_of_mem_zero φ hx
    | succ m =>
      rw [ExteriorAlgebra.eq_zero_of_mem_intPiece_of_neg R E (by lia) hx, map_zero]

/-- The Koszul differential `⋀^{n+1} E → ⋀^n E`: contraction by `φ`, for an integer `n`. -/
noncomputable def intPowD (φ : Module.Dual R E) (n : ℤ) :
    ↥(ExteriorAlgebra.intPiece R E (n + 1)) →ₗ[R] ↥(ExteriorAlgebra.intPiece R E n) :=
  LinearMap.codRestrict _
    (contraction φ ∘ₗ (ExteriorAlgebra.intPiece R E (n + 1)).subtype)
    (fun x ↦ contraction_mem_intPiece φ n x.2)

/-- The element `intPowD φ n x` of the exterior algebra is the contraction of `x` by `φ`. -/
@[simp]
theorem intPowD_coe (φ : Module.Dual R E) (n : ℤ) (x : ↥(ExteriorAlgebra.intPiece R E (n + 1))) :
    (intPowD φ n x : ExteriorAlgebra R E) = contraction φ (x : ExteriorAlgebra R E) :=
  rfl

end Koszul

end
