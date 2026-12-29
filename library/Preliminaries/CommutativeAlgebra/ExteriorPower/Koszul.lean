/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/LinearAlgebra/ExteriorPower/Koszul.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Koszul contraction and the exterior power of `M × R`

For a linear functional `φ : M →ₗ[R] R` this file builds the contraction
`exteriorPower.contraction φ n : ⋀[R]^(n + 1) M →ₗ[R] ⋀[R]^n M`, the left wedge multiplication
`exteriorPower.wedgeLeft e n : ⋀[R]^n M →ₗ[R] ⋀[R]^(n + 1) M` by a vector `e`, and the Koszul
identity relating them. Taking `φ` to be a projection with `φ e = 1` turns the identity into a
splitting, which yields `⋀[R]^(p + 1) (M × R) ≃ ⋀[R]^(p + 1) M × ⋀[R]^p M`.

## Main definitions

* `exteriorPower.contraction`: contraction of `⋀[R]^(n + 1) M` against `φ : M →ₗ[R] R`.
* `exteriorPower.wedgeLeft`: left multiplication `x ↦ e ∧ x` on exterior powers.
-/

@[expose] public section

open Function

namespace exteriorPower

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-! ### Contraction against a linear functional -/

/-- Contraction of the `(n + 1)`-st exterior power against a linear functional `φ`: the unique
linear map sending `m₀ ∧ ⋯ ∧ mₙ` to `∑ i, (-1) ^ i • φ (mᵢ) • (m₀ ∧ ⋯ ∧ m̂ᵢ ∧ ⋯ ∧ mₙ)`. -/
@[sga "7 XII 1.3.1"]
noncomputable def contraction (φ : M →ₗ[R] R) (n : ℕ) :
    ⋀[R]^(n + 1) M →ₗ[R] ⋀[R]^n M :=
  alternatingMapLinearEquiv (AlternatingMap.alternatizeUncurryFin
    (LinearMap.smulRight φ (ιMulti R n : M [⋀^Fin n]→ₗ[R] ⋀[R]^n M)))

/-- The contraction of `v₀ ∧ ⋯ ∧ vₙ` against `φ` is
`∑ i, (-1) ^ i • φ (vᵢ) • (v₀ ∧ ⋯ ∧ v̂ᵢ ∧ ⋯ ∧ vₙ)`. -/
@[simp]
theorem contraction_ιMulti (φ : M →ₗ[R] R) (n : ℕ) (v : Fin (n + 1) → M) :
    contraction φ n (ιMulti R (n + 1) v) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • φ (v i) • ιMulti R n (i.removeNth v) := by
  rw [contraction, alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.alternatizeUncurryFin_apply]
  simp [LinearMap.smulRight_apply]

/-! ### Left wedge multiplication -/

/-- Left multiplication by a vector `e`, as a linear map `⋀[R]^n M →ₗ[R] ⋀[R]^(n + 1) M`. -/
@[ega "III 1.1.7"]
noncomputable def wedgeLeft (e : M) (n : ℕ) : ⋀[R]^n M →ₗ[R] ⋀[R]^(n + 1) M :=
  alternatingMapLinearEquiv
    ((ιMulti R (n + 1) : M [⋀^Fin (n + 1)]→ₗ[R] ⋀[R]^(n + 1) M).curryLeft e)

/-- Wedging `v₀ ∧ ⋯ ∧ vₙ₋₁` with `e` on the left gives `e ∧ v₀ ∧ ⋯ ∧ vₙ₋₁`. -/
@[simp]
theorem wedgeLeft_ιMulti (e : M) (n : ℕ) (v : Fin n → M) :
    wedgeLeft e n (ιMulti R n v) = ιMulti R (n + 1) (Fin.cons e v) := by
  rw [wedgeLeft, alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- Left wedge multiplication, read in the exterior algebra: it is multiplication by `ι R e`. -/
@[simp, ega "III 1.1.7"]
theorem coe_wedgeLeft (e : M) (n : ℕ) (x : ⋀[R]^n M) :
    (wedgeLeft e n x : ExteriorAlgebra R M) =
      ExteriorAlgebra.ι R e * (x : ExteriorAlgebra R M) := by
  have key : (⋀[R]^(n + 1) M).subtype ∘ₗ wedgeLeft (R := R) e n =
      LinearMap.mulLeft R (ExteriorAlgebra.ι R e) ∘ₗ (⋀[R]^n M).subtype := by
    ext v
    simp [wedgeLeft_ιMulti, ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]
  exact LinearMap.congr_fun key x

end exteriorPower
