/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Data.ENat.BigOperators
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.Tactic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.LengthLinearMap
public import Preliminaries.CommutativeAlgebra.OrderOfVanishing.ResidualCokernel
public import Preliminaries.HomologicalAlgebra.ProjectiveResolution.ExtCocycles
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.BettiNumber

/-!
# Betti numbers and minimal free resolutions

Let $R$ be a local ring with maximal ideal $\mathfrak m$ and residue field $k$, and $P \to M$ a
resolution of an $R$-module by finite free modules which is minimal: the differentials have image
in $\mathfrak m P$.  Then the complex $\operatorname{Hom}_R(P, k)$ has zero differential, so
$\beta_n^R(M) = \dim_k \operatorname{Ext}^n_R(M, k)$ is the rank of $P_n$.

## Main results

* `IsLocalRing.length_ext_residueField_eq_length_hom`: $\operatorname{Ext}^n_R(M, k)$ and
  $\operatorname{Hom}_R(P_n, k)$ have the same length.
* `IsLocalRing.bettiNumber_eq_finrank_of_range_le_smul_top`: the Betti numbers are the ranks of a
  minimal free resolution.

## Implementation notes

Ext is computed from the resolution with `CategoryTheory.ProjectiveResolution.length_ext_eq`;
that the residue field has length one is AxiomMath's
`DCAG.OrderOfVanishing.length_residueField`.

## Tags

Betti number, minimal free resolution
-/

public section

universe u

open CategoryTheory Abelian Limits

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] {M : Type u} [AddCommGroup M] [Module R M]
  (P : ProjectiveResolution (ModuleCat.of R M))

/-- A morphism with image in $\mathfrak m Y$ composes to zero with every morphism from `Y` to the
residue field. -/
theorem comp_eq_zero_of_range_le_smul_top {X Y : ModuleCat.{u} R} (f : X ⟶ Y)
    (hf : LinearMap.range f.hom ≤ maximalIdeal R • (⊤ : Submodule R Y))
    (g : Y ⟶ ModuleCat.of R (ResidueField R)) : f ≫ g = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  change g.hom (f.hom x) = 0
  refine Submodule.smul_induction_on (hf ⟨x, rfl⟩) (fun a ha y _ ↦ ?_) fun y₁ y₂ h₁ h₂ ↦ ?_
  · rw [map_smul]
    exact DCAG.OrderOfVanishing.smul_residueField_eq_zero ha _
  · rw [map_add, h₁, h₂, add_zero]

variable (hmin : ∀ n (g : P.complex.X n ⟶ ModuleCat.of R (ResidueField R)),
  P.complex.d (n + 1) n ≫ g = 0)

include hmin in
/-- For a projective resolution `P` of `M` such that every morphism $P_n \to k$ is a cocycle,
$\operatorname{Ext}^n_R(M, k)$ and $\operatorname{Hom}_R(P_n, k)$ have the same length. -/
theorem length_ext_residueField_eq_length_hom (n : ℕ) :
    Module.length R (Ext.{u} (ModuleCat.of R M) (ModuleCat.of R (ResidueField R)) n) =
      Module.length R (P.complex.X n ⟶ ModuleCat.of R (ResidueField R)) := by
  have hD : ∀ m, P.homD R (ModuleCat.of R (ResidueField R)) m = 0 :=
    fun m ↦ LinearMap.ext (hmin m)
  have hker : LinearMap.ker (P.homD R (ModuleCat.of R (ResidueField R)) n) = ⊤ := by
    rw [hD]
    exact LinearMap.ker_zero
  have hB : P.homCoboundaries R (ModuleCat.of R (ResidueField R)) n = ⊥ := by
    cases n with
    | zero => exact P.homCoboundaries_zero R (ModuleCat.of R (ResidueField R))
    | succ n => rw [ProjectiveResolution.homCoboundaries_succ, hD, LinearMap.range_zero]
  rw [P.length_ext_eq R]
  exact ((Submodule.quotEquivOfEqBot _ (by
    rw [hB, Submodule.comap_bot, Submodule.ker_subtype])).trans
      (LinearEquiv.ofTop _ hker)).length_eq

include hmin in
/-- For a projective resolution `P` of `M` such that every morphism $P_n \to k$ is a cocycle, the
`n`-th Betti number of `M` is the rank of `P n`, if this module is finite free. -/
theorem bettiNumber_eq_finrank (n : ℕ) [Module.Free R (P.complex.X n)]
    [Module.Finite R (P.complex.X n)] :
    bettiNumber R M n = Module.finrank R (P.complex.X n) := by
  refine bettiNumber_eq_of_length_eq ?_
  rw [length_ext_residueField_eq_length_hom P hmin, ModuleCat.homLinearEquiv.length_eq,
    Module.length_linearMap_of_free, DCAG.OrderOfVanishing.length_residueField, mul_one]

/-- **The Betti numbers are the ranks of a minimal free resolution.**  Let `P` be a resolution of
a module `M` over a local ring `R` by finite free modules whose differentials have image in
$\mathfrak m P$.  Then $\beta_n^R(M)$ is the rank of `P n`. -/
theorem bettiNumber_eq_finrank_of_range_le_smul_top
    (hP : ∀ n, LinearMap.range (P.complex.d (n + 1) n).hom ≤
      maximalIdeal R • (⊤ : Submodule R (P.complex.X n)))
    (n : ℕ) [Module.Free R (P.complex.X n)] [Module.Finite R (P.complex.X n)] :
    bettiNumber R M n = Module.finrank R (P.complex.X n) :=
  bettiNumber_eq_finrank P (fun n g ↦ comp_eq_zero_of_range_le_smul_top _ (hP n) g) n

end IsLocalRing
