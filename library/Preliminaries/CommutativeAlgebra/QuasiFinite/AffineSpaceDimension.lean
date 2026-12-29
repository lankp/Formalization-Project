/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/QuasiFinite/AffineSpaceDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Preliminaries.CommutativeAlgebra.QuasiFinite.Dimension

/-!
# Dimension of a quasi-finite algebra over a polynomial ring

## Main results

* `ringKrullDim_le_natCard_of_quasiFinite_mvPolynomial`: a quasi-finite algebra over
  `k[t_1, …, t_n]`, for a field `k`, has dimension at most `n`.

## References

* [Stacks Project, Tag 00QF](https://stacks.math.columbia.edu/tag/00QF)
* [Stacks Project, Tag 00QG](https://stacks.math.columbia.edu/tag/00QG)
-/

@[expose] public section

namespace DCAG.QuasiFinite.AffineSpaceDimension

/-- A quasi-finite algebra has Krull dimension at most that of its base. This is Stacks 00QF, the
bound `height(𝔮) ≤ height(𝔮 ∩ R)` at a prime where `R → S` is quasi-finite, taken over all primes
of `S` at once; no finiteness hypothesis on `R → S` is needed. -/
private lemma ringKrullDim_le_of_quasiFinite (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.QuasiFinite R S] : ringKrullDim S ≤ ringKrullDim R :=
  (ringKrullDim_le_iff_height_le _).2 fun {𝔮} _ ↦
    (WithBot.coe_le_coe.2
        (Ideal.height_le_height_of_liesOver_of_quasiFiniteAt (𝔮.under R) 𝔮)).trans
      Ideal.height_le_ringKrullDim_of_isPrime

/-- **Stacks 00QG.** Let `k` be a field and let `S` be a quasi-finite algebra over the polynomial
ring `k[t_i ; i ∈ σ]` in `n = #σ` variables. Then `dim(S) ≤ n`: a quasi-finite cover of
affine `n`-space has dimension at most `n`. -/
@[stacks 00QG "The source's `k[t_1, …, t_n] ⊂ S` with `S` of finite type over `k` and the map
quasi-finite is weakened to `Algebra.QuasiFinite (MvPolynomial σ k) S` with `Finite σ`, which the
source's hypotheses imply (tag 00PM); neither finite type nor injectivity is used."]
public theorem _root_.ringKrullDim_le_natCard_of_quasiFinite_mvPolynomial (k : Type*) [Field k]
    {σ S : Type*} [Finite σ] [CommRing S] [Algebra (MvPolynomial σ k) S]
    [Algebra.QuasiFinite (MvPolynomial σ k) S] : ringKrullDim S ≤ Nat.card σ :=
  (ringKrullDim_le_of_quasiFinite (MvPolynomial σ k) S).trans_eq <| by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
      ENat.card_eq_coe_natCard]; rfl

end DCAG.QuasiFinite.AffineSpaceDimension

@[expose] public section

end
