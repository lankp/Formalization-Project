/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/RingTheory/Localization/Ideal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Ideal.Operations
public import Preliminaries.CommutativeAlgebra.Jacobson.Ideal
import Preliminaries.Tags.StacksAttribute

/-! # Localization and quotients of rings -/

add_to_stacks 00CT "(1)" Ideal.localized'_eq_map
add_to_stacks 02C9 IsLocalization.map_under
add_to_stacks 00E3 IsLocalization.primeSpectrumOrderIso

@[expose] public section

variable {A : Type*} [CommRing A] (S : Submonoid A) (I : Ideal A)
variable (A_S : Type*) [CommRing A_S] [Algebra A A_S] [IsLocalization S A_S]

/-- Localizing the submodule `I • ⊤` gives the extended ideal acting on the localized module.

Three Mathlib rewrites in one place — `Submodule.localized'_smul`, `Ideal.localized'_eq_map`,
`Submodule.localized'_top` — which is the idiom Mathlib itself uses at
`RingTheory/Support.lean`'s `Module.support_quotient`. -/
theorem Submodule.localized'_smul_top {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module A X] [Module A Y] [Module A_S Y] [IsScalarTower A A_S Y]
    (φ : X →ₗ[A] Y) [IsLocalizedModule S φ] :
    (I • (⊤ : Submodule A X)).localized' A_S S φ = I.map (algebraMap A A_S) • ⊤ := by
  rw [Submodule.localized'_smul, Ideal.localized'_eq_map, Submodule.localized'_top]
