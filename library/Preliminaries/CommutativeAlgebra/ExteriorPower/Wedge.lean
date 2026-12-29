/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/LinearAlgebra/ExteriorPower/Wedge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Preliminaries.CommutativeAlgebra.ExteriorPower.Koszul

/-!
# The bigraded wedge product of exterior powers

The exterior powers `⋀[R]^p M` are the graded pieces of `ExteriorAlgebra R M`, so the
multiplication of the exterior algebra restricts to an `R`-bilinear map
`⋀[R]^p M × ⋀[R]^q M → ⋀[R]^(p + q) M`.  This file builds that map,
`exteriorPower.wedgeMul`, and proves the identities that make the exterior powers a graded
`R`-algebra: graded commutativity and associativity.

## Main definitions

* `exteriorPower.wedgeMul`: the wedge product `⋀[R]^p M →ₗ[R] ⋀[R]^q M →ₗ[R] ⋀[R]^(p + q) M`.
-/

@[expose] public noncomputable section

namespace exteriorPower

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-! ### The wedge product -/

/-- The wedge product `⋀^p M × ⋀^q M → ⋀^{p+q} M`, as an `R`-bilinear map: the product of the
exterior algebra restricted to its graded pieces. -/
def wedgeMul (p q : ℕ) : ⋀[R]^p M →ₗ[R] ⋀[R]^q M →ₗ[R] ⋀[R]^(p + q) M :=
  LinearMap.mk₂ R
    (fun x y ↦ ⟨(x : ExteriorAlgebra R M) * (y : ExteriorAlgebra R M),
      SetLike.mul_mem_graded x.2 y.2⟩)
    (fun x₁ x₂ y ↦ Subtype.ext (by simpa using add_mul (x₁ : ExteriorAlgebra R M) x₂ y))
    (fun c x y ↦ Subtype.ext (by simp))
    (fun x y₁ y₂ ↦ Subtype.ext (by simpa using mul_add (x : ExteriorAlgebra R M) y₁ y₂))
    (fun c x y ↦ Subtype.ext (by simp))

/-- The wedge product of `x` and `y` is their product in the exterior algebra. -/
@[simp]
theorem wedgeMul_apply_coe (p q : ℕ) (x : ⋀[R]^p M) (y : ⋀[R]^q M) :
    ((wedgeMul p q x y : ⋀[R]^(p + q) M) : ExteriorAlgebra R M) =
      (x : ExteriorAlgebra R M) * (y : ExteriorAlgebra R M) := rfl

end exteriorPower

end
