/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/GoingUpGoingDown/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Going down for ring maps

## Main definitions

* `RingHom.LiesOver`: a prime of `S` lies over a prime of `R` along a ring map `R →+* S`.
* `RingHom.GoingDown`, `RingHom.SatisfiesGoingDown`: going down, for ideals and for points of the
  spectra. Mathlib's `Algebra.HasGoingDown` is the notion for algebras.
-/

@[expose] public section

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `q` lies over `p` along `φ` if `φ⁻¹(q) = p`. -/
def RingHom.LiesOver (φ : R →+* S) (q : Ideal S) (p : Ideal R) : Prop :=
  q.comap φ = p

/-- A ring map *satisfies going down* if, for all primes `p ≤ p'` of `R` and every prime `q'` of `S`
over `p'`, there is a prime `q ≤ q'` of `S` over `p`. -/
def RingHom.GoingDown (φ : R →+* S) : Prop :=
  ∀ (p p' : Ideal R), p.IsPrime → p'.IsPrime → p ≤ p' →
    ∀ (q' : Ideal S), q'.IsPrime → RingHom.LiesOver φ q' p' →
      ∃ (q : Ideal S), q.IsPrime ∧ q ≤ q' ∧ RingHom.LiesOver φ q p

open PrimeSpectrum

/-- A ring map *satisfies going down* if, for all `p ≤ p'` in `Spec R` and every `q'` in `Spec S`
over `p'`, there is `q ≤ q'` in `Spec S` over `p`. -/
def RingHom.SatisfiesGoingDown {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) : Prop :=
  ∀ (p p' : PrimeSpectrum R), p ≤ p' →
    ∀ (q' : PrimeSpectrum S), comap φ q' = p' →
      ∃ (q : PrimeSpectrum S), q ≤ q' ∧ comap φ q = p
