/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/IdealPowerQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import SchemeTheory.PropertiesOfSchemes.SubmoduleCompleteLattice

/-!
# Multiples of a sheaf of modules by powers of an ideal sheaf

## Main definitions

* `DCAG.Algebraization.idealPowerMultiple`: the submodule `I ^ n M`.
* `DCAG.Algebraization.idealPowerQuotient`: the quotient `M / I ^ n M`.

## References

* [Stacks Project, Tag 0EI8](https://stacks.math.columbia.edu/tag/0EI8)
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open scoped AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

/-- The submodule `I ^ n M` of a sheaf of modules `M`: the least one that contains `I(U) ^ n M(U)`
for every affine open `U`. -/
noncomputable def idealPowerMultiple {X : Scheme.{u}} (I : X.IdealSheafData)
    (n : ℕ) (M : X.Modules) : M.Submodule :=
  sInf { N | ∀ U : X.affineOpens,
    I.ideal U ^ n • (⊤ : Submodule Γ(X, U) Γ(M, U)) ≤
      N.toSubmodule.obj (op U.1) }

/-- The quotient `M / I ^ n M`. -/
noncomputable abbrev idealPowerQuotient {X : Scheme.{u}} (I : X.IdealSheafData)
    (n : ℕ) (M : X.Modules) : X.Modules :=
  cokernel ((idealPowerMultiple I n M).ι)

/-- `I ^ n M ⊆ N` if and only if `I(U) ^ n M(U) ⊆ N(U)` for every affine open `U`. -/
lemma idealPowerMultiple_le_iff {X : Scheme.{u}} (I : X.IdealSheafData)
    (n : ℕ) (M : X.Modules) (N : M.Submodule) :
    idealPowerMultiple I n M ≤ N ↔
      ∀ U : X.affineOpens,
        I.ideal U ^ n • (⊤ : Submodule Γ(X, U) Γ(M, U)) ≤
      N.toSubmodule.obj (op U.1) := by
  refine ⟨fun h U ↦ le_trans ?_ (h (op U.1)), fun h ↦ sInf_le h⟩
  change _ ≤ (sInf ((fun P : M.Submodule ↦ P.toSubmodule) ''
    {P : M.Submodule | ∀ V : X.affineOpens,
      I.ideal V ^ n • (⊤ : Submodule Γ(X, V) Γ(M, V)) ≤
        P.toSubmodule.obj (op V.1)})).obj (op U.1)
  rw [PresheafOfModules.Submodule.sInf_obj]
  refine le_iInf₂ fun P hP ↦ ?_
  obtain ⟨Q, hQ, rfl⟩ := hP
  exact hQ U

end DCAG.Algebraization
