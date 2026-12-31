/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/DifferentialGradedAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Defs
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# The Koszul differential graded algebra

For a module `E` over a commutative ring `R`, an `R`-linear functional
`φ : E →ₗ[R] R` determines the Koszul complex. Its graded algebra is the exterior
algebra of `E`; its differential lowers exterior degree by one, squares to zero, and
is the unique graded derivation whose value on a generator `e` is `φ e`.

## Main definitions

* `Koszul.HomologicalDifferentialGradedExteriorAlgebra`: a differential graded
  exterior algebra, expressed by its action on scalars and on products with generators.
* `Koszul.differentialGradedAlgebra`: the Koszul differential graded algebra
  associated to a linear functional.

## Main results

* `Koszul.HomologicalDifferentialGradedExteriorAlgebra.differential_mul_of_mem`:
  the full signed Leibniz rule on homogeneous elements.

## References

* [The Stacks Project, Tag 0622](https://stacks.math.columbia.edu/tag/0622)
-/

@[expose] public section

namespace Koszul

universe u v

open scoped ExteriorAlgebra

variable {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]

/-- A homological differential graded algebra whose underlying graded algebra is the
exterior algebra `⋀[R] E`. -/
structure HomologicalDifferentialGradedExteriorAlgebra (φ : E →ₗ[R] R) where
  /-- The differential on the exterior algebra. -/
  differential : ExteriorAlgebra R E →ₗ[R] ExteriorAlgebra R E
  /-- The differential lowers exterior degree by one. -/
  differential_mem : ∀ (n : ℕ) {x : ExteriorAlgebra R E}, x ∈ ⋀[R]^(n + 1) E →
    differential x ∈ ⋀[R]^n E
  /-- The differential vanishes on scalars. -/
  differential_algebraMap : ∀ r : R,
    differential (algebraMap R (ExteriorAlgebra R E) r) = 0
  /-- The graded Leibniz rule on the degree-one generators. -/
  differential_ι_mul : ∀ (e : E) (x : ExteriorAlgebra R E),
    differential (ExteriorAlgebra.ι R e * x) =
      φ e • x - ExteriorAlgebra.ι R e * differential x
  /-- The differential squares to zero. -/
  differential_sq_zero : ∀ x, differential (differential x) = 0

namespace HomologicalDifferentialGradedExteriorAlgebra

/-- The full homological graded Leibniz rule. If `a` has exterior degree `n`, then
`d (a * b) = d a * b + (-1) ^ n • (a * d b)` for every `b`. -/
theorem differential_mul_of_mem {φ : E →ₗ[R] R}
    (A : HomologicalDifferentialGradedExteriorAlgebra φ) (n : ℕ)
    {a : ExteriorAlgebra R E} (ha : a ∈ ⋀[R]^n E) (b : ExteriorAlgebra R E) :
    A.differential (a * b) =
      A.differential a * b + ((-1 : R) ^ n) • (a * A.differential b) := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [A.differential_algebraMap]
    simp [Algebra.algebraMap_eq_smul_one]
  | add x y n hx hy ihx ihy =>
    simp only [add_mul, map_add, ihx, ihy, smul_add]
    abel
  | mem_mul x hx n y hy ih =>
    obtain ⟨e, rfl⟩ := hx
    rw [mul_assoc, A.differential_ι_mul, A.differential_ι_mul, ih]
    simp only [pow_succ, mul_neg, mul_one, neg_smul, mul_add, sub_mul,
      smul_mul_assoc, mul_smul_comm, mul_assoc]
    abel

end HomologicalDifferentialGradedExteriorAlgebra

/-- The Koszul differential graded algebra `K•(φ)`: its underlying graded algebra is
the exterior algebra `⋀[R] E`, and its differential is contraction by `φ`. See also
[SGA, 6 VII 1.1]. See also [EGA, III 1.1.1]. -/
@[stacks 0622, sga "3 III 4.6.1" "definition"]
noncomputable def differentialGradedAlgebra (φ : E →ₗ[R] R) :
    HomologicalDifferentialGradedExteriorAlgebra φ where
  differential := Koszul.contraction φ
  differential_mem := Koszul.contraction_mem φ
  differential_algebraMap := CliffordAlgebra.contractLeft_algebraMap (0 : QuadraticForm R E) φ
  differential_ι_mul := CliffordAlgebra.contractLeft_ι_mul φ
  differential_sq_zero := CliffordAlgebra.contractLeft_contractLeft φ

/-- The differential of the Koszul differential graded algebra is contraction by `φ`. -/
@[simp]
theorem differentialGradedAlgebra_differential (φ : E →ₗ[R] R) :
    (differentialGradedAlgebra φ).differential = Koszul.contraction φ := rfl

end Koszul
