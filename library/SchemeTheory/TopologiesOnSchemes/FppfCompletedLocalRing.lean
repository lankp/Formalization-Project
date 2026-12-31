/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/FppfCompletedLocalRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Local rings and completions in a big fppf site

A big fppf site contains the spectra of the local rings of its schemes. A completion of a ring `R`
has at most as many elements as there are sequences in `R`.

## Main results

* `AlgebraicGeometry.BigFppfSite.contains_spec_stalk_of_contains`
* `AlgebraicGeometry.cardinal_mk_adicCompletion_le`

## References

* [Stacks Project, Tag 07YM](https://stacks.math.columbia.edu/tag/07YM)
-/

@[expose] public noncomputable section

open CategoryTheory Cardinal

universe u

namespace AlgebraicGeometry

/-- An adic completion of `R` has at most as many elements as there are sequences in `R`. -/
theorem cardinal_mk_adicCompletion_le {R : Type u} [CommRing R] (I : Ideal R) :
    Cardinal.mk (AdicCompletion I R) ≤ Cardinal.mk R ^ Cardinal.aleph0 := by
  calc
    Cardinal.mk (AdicCompletion I R) ≤ Cardinal.mk (AdicCompletion.AdicCauchySequence I R) :=
      Cardinal.mk_le_of_surjective (AdicCompletion.mk_surjective I R)
    _ ≤ Cardinal.mk (ℕ → R) := Cardinal.mk_le_of_injective Subtype.val_injective
    _ = Cardinal.mk R ^ Cardinal.aleph0 := by simp

namespace BigFppfSite

variable (B : BigFppfSite.{u})

/-- The spectrum of a ring is in the site iff `max ℵ₀ #R` is below the cutoff. -/
private theorem contains_spec_iff {R : Type u} [CommRing R] :
    B.Contains (Spec (.of R)) ↔ max Cardinal.aleph0 (Cardinal.mk R) < B.cutoff := by
  change (Spec (.of R)).size < B.cutoff ↔ _
  rw [Scheme.size_Spec]

/-- The spectrum of a local ring of a scheme in the site is in the site. -/
theorem contains_spec_stalk_of_contains {X : Scheme.{u}} (hX : B.Contains X) (x : X) :
    B.Contains (Spec (.of (X.presheaf.stalk x))) := by
  rw [contains_spec_iff]
  exact max_lt B.aleph0_lt_cutoff (lt_of_le_of_lt (Scheme.mk_stalk_le_size X x) hX)

end BigFppfSite

end AlgebraicGeometry
