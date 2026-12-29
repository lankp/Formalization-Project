/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Resolution.MinimalResolutionOfGenerators
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.BettiNumberMinimal

/-!
# Betti numbers and the length of Ext into the residue field

For a finite module $M$ over a Noetherian local ring $R$ with residue field $\kappa$, the
$R$-module $\operatorname{Ext}^n_R(M, \kappa)$ has length the $n$-th Betti number of $M$.

## Main results

* `IsLocalRing.length_ext_residueField_eq_bettiNumber`: the length of
  $\operatorname{Ext}^n_R(M, \kappa)$ is $\beta_n^R(M)$.
* `IsLocalRing.isFiniteLength_ext_residueField`: this length is finite.
* `IsLocalRing.finite_and_finrank_ext_residueField`: $\operatorname{Ext}^n_R(M, \kappa)$ is a
  finite-dimensional $\kappa$-vector space, of dimension $\beta_n^R(M)$.

## Tags

local ring, Betti number, Ext, minimal free resolution
-/

public section

universe u

open CategoryTheory CategoryTheory.Abelian

namespace IsLocalRing

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- For a finite module $M$ over a Noetherian local ring $R$ with residue field $\kappa$, the
$R$-module $\operatorname{Ext}^n_R(M, \kappa)$ has length $\beta_n^R(M)$, that is, it is
isomorphic to $\kappa^{\oplus \beta_n^R(M)}$: a minimal free resolution $P$ of $M$
(`IsLocalRing.exists_projectiveResolution_range_le_smul_top`) has $P_n$ free of rank
$\beta_n^R(M)$ (`IsLocalRing.bettiNumber_eq_finrank_of_range_le_smul_top`), and the complex
$\operatorname{Hom}_R(P, \kappa)$ has zero differentials
(`IsLocalRing.length_ext_residueField_eq_length_hom`). -/
theorem length_ext_residueField_eq_bettiNumber (n : ℕ) :
    Module.length R (Ext.{u} (ModuleCat.of R M) (ModuleCat.of R (ResidueField R)) n) =
      bettiNumber R M n := by
  obtain ⟨P, hP, hmin⟩ := exists_projectiveResolution_range_le_smul_top (R := R) M
  have := (hP n).1
  have := (hP n).2
  rw [bettiNumber_eq_finrank_of_range_le_smul_top P hmin n,
    length_ext_residueField_eq_length_hom P
      (fun n g ↦ comp_eq_zero_of_range_le_smul_top _ (hmin n) g) n,
    ModuleCat.homLinearEquiv.length_eq, Module.length_linearMap_of_free,
    DCAG.OrderOfVanishing.length_residueField, mul_one]

/-- For a finite module $M$ over a Noetherian local ring $R$ with residue field $\kappa$, the
$R$-module $\operatorname{Ext}^n_R(M, \kappa)$ has finite length, so that the Betti number
$\beta_n^R(M)$ is its length, and not the value given to an infinite length. -/
theorem isFiniteLength_ext_residueField (n : ℕ) :
    IsFiniteLength R (Ext.{u} (ModuleCat.of R M) (ModuleCat.of R (ResidueField R)) n) := by
  rw [← Module.length_ne_top_iff, length_ext_residueField_eq_bettiNumber]
  exact ENat.natCast_ne_top _

/-- For a finite module $M$ over a Noetherian local ring $R$ with residue field $\kappa$, the module
$\operatorname{Ext}^n_R(M, \kappa)$ with any structure of a $\kappa$-vector space compatible with
that of an $R$-module is finite-dimensional, of dimension $\beta_n^R(M)$. -/
theorem finite_and_finrank_ext_residueField (n : ℕ)
    [Module (ResidueField R) (Ext.{u} (ModuleCat.of R M) (ModuleCat.of R (ResidueField R)) n)]
    [IsScalarTower R (ResidueField R)
      (Ext.{u} (ModuleCat.of R M) (ModuleCat.of R (ResidueField R)) n)] :
    Module.Finite (ResidueField R)
        (Ext.{u} (ModuleCat.of R M) (ModuleCat.of R (ResidueField R)) n) ∧
      Module.finrank (ResidueField R)
        (Ext.{u} (ModuleCat.of R M) (ModuleCat.of R (ResidueField R)) n) = bettiNumber R M n := by
  have h := (Module.length_eq_of_surjective (S := R) (R := ResidueField R)
    (M := Ext.{u} (ModuleCat.of R M) (ModuleCat.of R (ResidueField R)) n)
      residue_surjective).symm.trans (length_ext_residueField_eq_bettiNumber R M n)
  have hfin : Module.Finite (ResidueField R)
      (Ext.{u} (ModuleCat.of R M) (ModuleCat.of R (ResidueField R)) n) := by
    have := (isFiniteLength_iff_isNoetherian_isArtinian.1
      (Module.length_ne_top_iff.1 (h.trans_ne (ENat.natCast_ne_top _)))).1
    infer_instance
  exact ⟨hfin, by exact_mod_cast (Module.length_eq_finrank _ _).symm.trans h⟩

end IsLocalRing
