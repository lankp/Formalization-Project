/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Equidimensional/FlatLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Topology.Dimension.Equidimensional
import Preliminaries.Tags.EgaSgaAttribute

@[expose] public section

/-!
# Stacks Tag 0AW4 (Lemma 15.111.3)

Let `A → B` be a flat local map of Noetherian local rings with `B` catenary and
`Spec(B)` equidimensional. Then (1) `Spec(B / pB)` is equidimensional for every
prime `p ⊆ A`, and (2) `A` is catenary and `Spec(A)` is equidimensional.

## Proof outline

Catenarity of `Spec B` makes `coheight` drop by exactly one along covering pairs, and with
equidimensionality this gives `height Q + coheight Q = dim B` for every prime `Q` of `B`. A prime
`Q` minimal over `pB` lies over `p` by going down, and has `height Q = height p` by the height
formula for flat maps (`Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown`), which gives (1).
Comparing the height formula at the closed points for `A → B` and for `A ⧸ p → B ⧸ pB` gives
`height p + dim (A ⧸ p) = dim A`; applied to `A ⧸ p` this shows `p ↦ dim (A ⧸ p)` is a dimension
function, so `A` is catenary (Stacks 02IA), and applied to minimal primes that `A` is
equidimensional.
-/

/-- The coheight of a prime `P` equals the Krull dimension of the quotient
`R ⧸ P`. -/
lemma coheight_eq_ringKrullDim_quotient {R : Type*} [CommRing R] (P : PrimeSpectrum R) :
    (Order.coheight P : WithBot ℕ∞) = ringKrullDim (R ⧸ P.asIdeal) := by
  rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
  rfl
