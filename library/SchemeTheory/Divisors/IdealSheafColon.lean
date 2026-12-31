/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/IdealSheafColon.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Preliminaries.CommutativeAlgebra.Localization.ColonIdeal

/-!
# The quotient of two ideal sheaves

Let `ℐ` and `𝒥` be quasi-coherent ideal sheaves on a scheme, `𝒥` of finite type. The ideals `(ℐ(U) :
𝒥(U))` over the affine opens `U` form a quasi-coherent ideal sheaf `(ℐ : 𝒥)`.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.colon`: the ideal sheaf `(ℐ : 𝒥)`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.mul_colon_le`: the inclusion `𝒥 (ℐ : 𝒥) ≤ ℐ`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The ideal sheaf `(ℐ : 𝒥)`, for `𝒥` of finite type: its sections over an affine open `U` are the
functions `a` with `a 𝒥(U) ⊆ ℐ(U)`. -/
def colon (I J : X.IdealSheafData)
    (hJ : ∀ U : X.affineOpens, (J.ideal U : Submodule Γ(X, U) Γ(X, U)).FG) :
    X.IdealSheafData where
  ideal U := (I.ideal U).colon ((J.ideal U : Ideal Γ(X, U)) : Set Γ(X, U))
  map_ideal_basicOpen U f := by
    let _ := U.2.isLocalization_basicOpen f
    exact (Ideal.map_colon_of_fg (Submonoid.powers f) Γ(X, X.basicOpen f)
      (I.ideal U) (J.ideal U) (hJ U)).trans
      (congrArg₂ (fun A B : Ideal Γ(X, X.basicOpen f) ↦ A.colon (B : Set Γ(X, X.basicOpen f)))
        (I.map_ideal_basicOpen U f) (J.map_ideal_basicOpen U f))

/-- The sections of `(ℐ : 𝒥)` over an affine open `U` are `(ℐ(U) : 𝒥(U))`. -/
@[simp]
theorem ideal_colon (I J : X.IdealSheafData)
    (hJ : ∀ U : X.affineOpens, (J.ideal U : Submodule Γ(X, U) Γ(X, U)).FG)
    (U : X.affineOpens) :
    (I.colon J hJ).ideal U =
      (I.ideal U).colon ((J.ideal U : Ideal Γ(X, U)) : Set Γ(X, U)) := rfl

/-- The product of `𝒥` and `(ℐ : 𝒥)` is contained in `ℐ`. -/
theorem mul_colon_le (I J : X.IdealSheafData)
    (hJ : ∀ U : X.affineOpens, (J.ideal U : Submodule Γ(X, U) Γ(X, U)).FG) :
    J * I.colon J hJ ≤ I := fun U ↦ by
  refine Ideal.mul_le.mpr fun a ha b hb ↦ ?_
  simpa only [smul_eq_mul, mul_comm a b] using (Submodule.mem_colon.mp hb) a ha

end AlgebraicGeometry.Scheme.IdealSheafData

end
