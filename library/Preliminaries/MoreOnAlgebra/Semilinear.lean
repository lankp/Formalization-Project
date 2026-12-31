/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/Semilinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.TensorAlgebra.Grading
public import Preliminaries.CommutativeAlgebra.TensorAlgebra.SemilinearMap
public import Preliminaries.MoreOnAlgebra.DifferentialGradedAlgebra

/-!
# Contraction of the exterior algebra under a semilinear base change

Let `σ : R →+* S` be a ring homomorphism, `g : M →ₛₗ[σ] N` a `σ`-semilinear map, and `φ`, `ψ`
functionals on `M`, `N` with `σ (φ m) = ψ (g m)`.  Then `ExteriorAlgebra.mapₛₗ σ g : ⋀(M) ⟶ ⋀(N)`
commutes with the contractions by `φ` and `ψ`.

## Main results

* `Koszul.mapₛₗ_contraction`: contraction commutes with a semilinear base change of the
  exterior algebra, for compatible functionals.
* `Koszul.contraction_mul_of_mem`: the graded Leibniz rule
  `d (x * y) = d x * y + (-1)ⁿ • (x * d y)` for a left factor `x` of exterior degree `n`, written
  for `Koszul.contraction` itself. This is
  `Koszul.HomologicalDifferentialGradedExteriorAlgebra.differential_mul_of_mem` at
  `Koszul.differentialGradedAlgebra`.
* `Koszul.contraction_eq_zero_of_mem_zero`: contraction annihilates exterior degree zero.

## References

* [Stacks Project, Tag 0622](https://stacks.math.columbia.edu/tag/0622)
* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
-/

@[expose] public section

open scoped ExteriorAlgebra

namespace Koszul

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S]
  {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module S N]

/-- Contraction commutes with a semilinear base change of the exterior algebra. If the
functional `ψ` on `N` pulls back along `g` to the functional `φ` on `M`, in the sense that
`σ (φ m) = ψ (g m)`, then `ExteriorAlgebra.mapₛₗ σ g` intertwines contraction by `φ` with
contraction by `ψ`. -/
theorem mapₛₗ_contraction (σ : R →+* S) (g : M →ₛₗ[σ] N)
    (φ : Module.Dual R M) (ψ : Module.Dual S N) (hg : ∀ m : M, σ (φ m) = ψ (g m))
    (a : ExteriorAlgebra R M) :
    ExteriorAlgebra.mapₛₗ σ g (contraction φ a) =
      contraction ψ (ExteriorAlgebra.mapₛₗ σ g a) := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [contraction, CliffordAlgebra.contractLeft_algebraMap, map_zero,
      ExteriorAlgebra.mapₛₗ_algebraMap, contraction,
      CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    exact (map_add _ _ _).symm
  | ι_mul x m hx =>
    rw [contraction, CliffordAlgebra.contractLeft_ι_mul, map_sub, ExteriorAlgebra.mapₛₗ_smul,
      map_mul, ExteriorAlgebra.mapₛₗ_ι, hg, hx, map_mul, ExteriorAlgebra.mapₛₗ_ι,
      contraction, CliffordAlgebra.contractLeft_ι_mul]

/-- The graded Leibniz rule for contraction, for a left factor of exterior degree `n`. This
is `Koszul.HomologicalDifferentialGradedExteriorAlgebra.differential_mul_of_mem` read at
`Koszul.differentialGradedAlgebra`, where the differential is `Koszul.contraction`. See also
[EGA, III 1.1.1]. -/
theorem contraction_mul_of_mem (φ : Module.Dual R M) (n : ℕ) {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^n M) (y : ExteriorAlgebra R M) :
    contraction φ (x * y) =
      contraction φ x * y + ((-1 : R) ^ n) • (x * contraction φ y) :=
  (differentialGradedAlgebra φ).differential_mul_of_mem n hx y

/-- Contraction annihilates exterior degree zero: the degree-zero part of the exterior
algebra is the image of the structure map, which contraction kills. -/
theorem contraction_eq_zero_of_mem_zero (φ : Module.Dual R M) {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^0 M) : contraction φ x = 0 := by
  rw [show (⋀[R]^0 M) = 1 from pow_zero _, Submodule.mem_one] at hx
  obtain ⟨r, rfl⟩ := hx
  exact CliffordAlgebra.contractLeft_algebraMap _ φ r

end Koszul
