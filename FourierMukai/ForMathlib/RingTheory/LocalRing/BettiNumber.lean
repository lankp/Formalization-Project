/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Betti numbers of a module over a local ring

For a local ring $R$ with residue field $\kappa$ and an $R$-module $M$, the $n$-th Betti number
of $M$ is $\beta_n^R(M) = \dim_\kappa \operatorname{Ext}^n_R(M, \kappa)$; for a finite module over
a Noetherian local ring it is the rank of the $n$-th term of a minimal free resolution of $M$.

## Main definitions

* `IsLocalRing.bettiNumber`: the Betti numbers.

## Main results

* `IsLocalRing.bettiNumber_eq_zero_of_hasProjectiveDimensionLT`: the Betti numbers vanish from
  the projective dimension on.

## Implementation notes

The module $\operatorname{Ext}^n_R(M, \kappa)$ is annihilated by the maximal ideal, so its
dimension over $\kappa$ is its length over $R$; the definition uses the length, which needs no
$\kappa$-module structure on Mathlib's `Ext`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 2.1
  (`lem:gulliksen`) and Lemma 3.1 (`lem:skyscraper`).

## Tags

Betti number, local ring, Ext
-/

universe u

open CategoryTheory Abelian

namespace IsLocalRing

variable (R : Type u) [CommRing R] [IsLocalRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-- The `n`-th Betti number $\beta_n^R(M)$ of a module `M` over a local ring `R` with residue
field $\kappa$: the length of the `R`-module $\operatorname{Ext}^n_R(M, \kappa)$, that is, its
dimension over $\kappa$ (zero if it is infinite). -/
noncomputable def bettiNumber (n : ℕ) : ℕ :=
  (Module.length R (Ext.{u} (ModuleCat.of R M) (ModuleCat.of R (ResidueField R)) n)).toNat

variable {R M}

/-- The Betti numbers of a module vanish from its projective dimension on. -/
theorem bettiNumber_eq_zero_of_hasProjectiveDimensionLT {d : ℕ}
    [HasProjectiveDimensionLT (ModuleCat.of R M) d] {n : ℕ} (hn : d ≤ n) :
    bettiNumber R M n = 0 := by
  have : Subsingleton (Ext.{u} (ModuleCat.of R M) (ModuleCat.of R (ResidueField R)) n) :=
    HasProjectiveDimensionLT.subsingleton (ModuleCat.of R M) d n hn _
  simp [bettiNumber]

end IsLocalRing
