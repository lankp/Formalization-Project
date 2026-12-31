/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
import Preliminaries.CommutativeAlgebra.Etale.ResidueFieldExtension
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import SchemeTheory.TopologiesOnSchemes.FppfAdicCompletion
import Mathlib.RingTheory.Algebraic.Cardinality
import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Cardinality

/-!
# Strict henselizations and their completions in the site

A big fppf site contains, with the spectrum of a local ring `R`, the spectra of its strict
henselizations and of their completions.

## Main results

* `AlgebraicGeometry.BigFppfSite.contains_spec_of_isHenselization`: henselizations with respect to
  an algebraic extension of the residue field.
* `AlgebraicGeometry.BigFppfSite.contains_spec_adicCompletion_of_isHenselization`: the completion of
  a strict henselization of the completion of `R`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 000R.

## Tags

fppf site, strict henselization, completion, cardinality
-/

public section

open AlgebraicGeometry Cardinal IsLocalRing

universe u

namespace AlgebraicGeometry.BigFppfSite

variable (B : BigFppfSite.{u}) {R : Type u} [CommRing R] [IsLocalRing R]

/-- The site contains the spectrum of a henselization of a local ring `R` with respect to an
algebraic extension of the residue field, such as a strict henselization, if it contains the
spectrum of `R`. -/
theorem contains_spec_of_isHenselization (hR : B.Contains (Spec (.of R))) (K : Type u) [Field K]
    [Algebra (ResidueField R) K] [Algebra.IsAlgebraic (ResidueField R) K] (A : Type u) [CommRing A]
    [IsLocalRing A] [Algebra R A] [IsHenselization R K A] : B.Contains (Spec (.of A)) := by
  obtain ⟨e, -⟩ := IsHenselization.exists_residueFieldEquiv (R := R) (L := K) (Rh := A)
  have h₀ : ℵ₀ ≤ (Spec (.of R)).size := (le_max_left _ _).trans (Scheme.size_Spec _).ge
  have h₁ : #R ≤ (Spec (.of R)).size := (le_max_right _ _).trans (Scheme.size_Spec (.of R)).ge
  have h₂ : #(ResidueField A) ≤ (Spec (.of R)).size :=
    (mk_congr e.toEquiv).symm.le.trans ((Algebra.IsAlgebraic.cardinalMk_le_max (ResidueField R)
      K).trans (max_le ((mk_le_of_surjective residue_surjective).trans h₁) h₀))
  exact Scheme.size_Spec_lt_of_mk_le B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit (.of A) hR
    (((IsHenselization.cardinalMk_le_max (R := R) (L := K)).trans
      (max_le (max_le h₁ h₂) h₀)).trans (self_le_power _ one_le_aleph0))

/-- The site contains the spectrum of the completion of a strict henselization of the completion of
a local ring `R` if it contains the spectrum of `R`. -/
theorem contains_spec_adicCompletion_of_isHenselization (hR : B.Contains (Spec (.of R)))
    [IsLocalRing (AdicCompletion (maximalIdeal R) R)] (K : Type u) [Field K]
    [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [Algebra.IsAlgebraic (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    (A : Type u) [CommRing A] [IsLocalRing A] [Algebra (AdicCompletion (maximalIdeal R) R) A]
    [IsHenselization (AdicCompletion (maximalIdeal R) R) K A] :
    B.Contains (Spec (.of (AdicCompletion (maximalIdeal A) A))) :=
  B.contains_spec_adicCompletion (B.contains_spec_of_isHenselization
    (B.contains_spec_adicCompletion hR (maximalIdeal R)) K A) _

end AlgebraicGeometry.BigFppfSite
