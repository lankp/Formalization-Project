/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/QuasiFinite/AffineSpaceDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Preliminaries.CommutativeAlgebra.QuasiFinite.Dimension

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

/-- A quasi-finite `R`-algebra has at most the Krull dimension of `R`. -/
private lemma ringKrullDim_le_of_quasiFinite (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.QuasiFinite R S] : ringKrullDim S ≤ ringKrullDim R :=
  (ringKrullDim_le_iff_height_le _).2 fun {𝔮} _ ↦
    (WithBot.coe_le_coe.2
        (Ideal.height_le_height_of_liesOver_of_quasiFiniteAt (𝔮.under R) 𝔮)).trans
      Ideal.height_le_ringKrullDim_of_isPrime

/-- A quasi-finite algebra over a polynomial ring in `n` variables over a field has Krull dimension
at most `n`. -/
@[stacks 00QG]
theorem _root_.ringKrullDim_le_natCard_of_quasiFinite_mvPolynomial (k : Type*) [Field k]
    {σ S : Type*} [Finite σ] [CommRing S] [Algebra (MvPolynomial σ k) S]
    [Algebra.QuasiFinite (MvPolynomial σ k) S] : ringKrullDim S ≤ Nat.card σ :=
  (ringKrullDim_le_of_quasiFinite (MvPolynomial σ k) S).trans_eq <| by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
      ENat.card_eq_coe_natCard]; rfl

end DCAG.QuasiFinite.AffineSpaceDimension
