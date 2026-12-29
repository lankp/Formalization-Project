/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.BettiNumber.Defs

/-!
# Betti numbers of a module over a local ring

For a local ring $R$ with residue field $\kappa$ and an $R$-module $M$, the $n$-th Betti number of
$M$ is $\beta_n^R(M) = \dim_\kappa \operatorname{Ext}^n_R(M, \kappa)$, `IsLocalRing.bettiNumber`;
for a finite module over a Noetherian local ring it is the rank of the $n$-th term of a minimal free
resolution of $M$.

## Main results

* `IsLocalRing.bettiNumber_eq_zero_of_hasProjectiveDimensionLT`: for a
  module of projective dimension less than `d`, the Betti numbers vanish from the `d`-th on.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 2.1
  (`lem:gulliksen`) and Lemma 3.1 (`lem:skyscraper`).

## Tags

Betti number, local ring, Ext
-/

public section

universe u

open CategoryTheory Abelian

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- A Betti number is the length of the Ext group, when that length is finite. -/
theorem bettiNumber_eq_of_length_eq {n m : ℕ}
    (h : Module.length R (Ext.{u} (ModuleCat.of R M) (ModuleCat.of R (ResidueField R)) n) = m) :
    bettiNumber R M n = m := by
  rw [bettiNumber, h, ENat.toNat_natCast]

/-- If the projective dimension of a module is less than `d`, its Betti numbers $\beta_n^R(M)$
vanish for $n \geq d$. -/
theorem bettiNumber_eq_zero_of_hasProjectiveDimensionLT {d : ℕ}
    [HasProjectiveDimensionLT (ModuleCat.of R M) d] {n : ℕ} (hn : d ≤ n) :
    bettiNumber R M n = 0 := by
  have : Subsingleton (Ext.{u} (ModuleCat.of R M) (ModuleCat.of R (ResidueField R)) n) :=
    HasProjectiveDimensionLT.subsingleton (ModuleCat.of R M) d n hn _
  exact bettiNumber_eq_of_length_eq (by simp)

end IsLocalRing
