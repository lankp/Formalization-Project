/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RingHom/FinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Preliminaries.Tags.StacksAttribute

/-!
# Syntomic morphisms

This file defines *global complete intersection over a field*, *local complete
intersection over a field*, and *syntomic ring map* (equivalently, *flat local complete
intersection*), and proves that being syntomic is local on the source: if a ring `S` is
covered by basic opens `D(g_i)` (i.e. the `g_i` generate the unit ideal of `S`) and each
composite `R → S_{g_i}` is syntomic, then `R → S` is syntomic.

Throughout, all rings are commutative with unit and all ring maps are unital ring
homomorphisms. For a ring map `R → S` we regard `S` as an `R`-algebra. For a prime `p`
of `R`, `κ(p)` denotes the residue field of `R` at `p`, realized here as
`IsLocalRing.ResidueField (Localization.AtPrime p)`. For `f ∈ S`, `S_f` denotes the
localization away from `f`, realized as `Localization.Away f`.

## Main definitions

* `IsGlobalCompleteIntersectionOver`
-/

@[expose] public section

/-- Let `k` be a field and `S` a finite-type `k`-algebra. `S` is a *global complete
intersection over `k`* if there are `n c : ℕ`, a surjective `k`-algebra homomorphism
`π : k[x_1, …, x_n] ↠ S`, and elements `f_1, …, f_c ∈ k[x_1, …, x_n]` with
`ker π = (f_1, …, f_c)` and `dim S = n − c`. By convention the zero ring is a global
complete intersection over every field `k`; this is what the `Subsingleton S` disjunct
records.

The Krull dimension `dim S` lives in `WithBot ℕ∞`, where truncated subtraction is
ill-behaved, so the condition `dim S = n − c` is written in the equivalent additive form
`ringKrullDim S + c = n` (which, in the relevant finite case, also encodes `c ≤ n`). -/
noncomputable def IsGlobalCompleteIntersectionOver
    (k : Type*) [Field k] (S : Type*) [CommRing S] [Algebra k S] : Prop :=
  Subsingleton S ∨
    ∃ (n c : ℕ) (π : MvPolynomial (Fin n) k →ₐ[k] S) (f : Fin c → MvPolynomial (Fin n) k),
      Function.Surjective π ∧
      RingHom.ker π.toRingHom = Ideal.span (Set.range f) ∧
      ringKrullDim S + (c : WithBot ℕ∞) = (n : WithBot ℕ∞)
