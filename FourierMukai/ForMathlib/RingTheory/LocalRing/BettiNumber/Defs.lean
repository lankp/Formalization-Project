/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Betti numbers of a module over a local ring: the definition

## Main definitions

* `IsLocalRing.bettiNumber`: for a local ring $R$ with residue field $\kappa$, the `n`-th Betti
  number of an $R$-module $M$ is $\beta_n^R(M) = \dim_\kappa \operatorname{Ext}^n_R(M, \kappa)$.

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

@[expose] public section

universe u

open CategoryTheory Abelian

namespace IsLocalRing

variable (R : Type u) [CommRing R] [IsLocalRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-- The `n`-th Betti number $\beta_n^R(M)$ of a module `M` over a local ring `R` with residue
field $\kappa$: the length of the `R`-module $\operatorname{Ext}^n_R(M, \kappa)$, that is, its
dimension over $\kappa$ (zero if it is infinite).  For `R` Noetherian and `M` finite the length is
finite (`IsLocalRing.isFiniteLength_ext_residueField`) and equals this dimension
(`IsLocalRing.finite_and_finrank_ext_residueField`). -/
noncomputable def bettiNumber (n : ℕ) : ℕ :=
  (Module.length R (Ext.{u} (ModuleCat.of R M) (ModuleCat.of R (ResidueField R)) n)).toNat

end IsLocalRing
