/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/ExteriorKoszulCompatibility.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.ExteriorDividedPowers
public import Preliminaries.MoreOnAlgebra.DifferentialGradedAlgebra
public import Preliminaries.Tags.StacksAttribute

/-! # The exterior divided powers are compatible with every Koszul differential

The divided powers of `DividedPowers.TateResolution.exteriorDividedPowerStructure` on
`⋀[R] (Fin r → R)` satisfy the compatibility `d (γₙ x) = d x · γₙ₋₁ x` of
`DividedPowers.TateResolution.IsCompatibleWithDifferential` for the contraction by any `R`-linear
functional on `Fin r → R`, hence in particular for the Koszul differential of any finite sequence
in `R`.

## References

* [Stacks Project, Tag 09PG](https://stacks.math.columbia.edu/tag/09PG)
* [Stacks Project, Tag 09PH](https://stacks.math.columbia.edu/tag/09PH)
* [Stacks Project, Tag 0GZ4](https://stacks.math.columbia.edu/tag/0GZ4)
-/

@[expose] public section

namespace DividedPowers.TateResolution

open scoped ExteriorAlgebra

universe u v w

section ContractLeft

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

/-- Contraction commutes with the algebra map induced by a linear map, after pulling back the
functional. -/
public theorem contractLeft_exteriorAlgebraMap (l : M →ₗ[R] N) (ψ : Module.Dual R N)
    (u : ExteriorAlgebra R M) :
    CliffordAlgebra.contractLeft ψ (ExteriorAlgebra.map l u) =
      ExteriorAlgebra.map l (CliffordAlgebra.contractLeft (ψ ∘ₗ l) u) := by
  induction u using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap,
      CliffordAlgebra.contractLeft_algebraMap, _root_.map_zero]
  | add x y hx hy => rw [_root_.map_add, _root_.map_add, _root_.map_add, _root_.map_add, hx, hy]
  | ι_mul x m hx =>
    rw [_root_.map_mul, ExteriorAlgebra.map_apply_ι, CliffordAlgebra.contractLeft_ι_mul,
      CliffordAlgebra.contractLeft_ι_mul, _root_.map_sub, _root_.map_smul, _root_.map_mul,
      ExteriorAlgebra.map_apply_ι, hx]
    rfl

/-- The graded Leibniz rule for contraction on the exterior algebra. -/
public theorem contractLeft_mul_of_mem (φ : Module.Dual R N) (n : ℕ)
    {a : ExteriorAlgebra R N} (ha : a ∈ ⋀[R]^n N) (b : ExteriorAlgebra R N) :
    CliffordAlgebra.contractLeft φ (a * b) =
      CliffordAlgebra.contractLeft φ a * b +
        ((-1 : R) ^ n) • (a * CliffordAlgebra.contractLeft φ b) :=
  (Koszul.differentialGradedAlgebra φ).differential_mul_of_mem n ha b

end ContractLeft

end DividedPowers.TateResolution

end
