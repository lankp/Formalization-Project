/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import SchemeTheory.Descent.SmoothAlgebra

/-!
# The Jacobian criterion for a quotient of a polynomial ring over a field

Let `S` be the quotient of a polynomial ring over a field `k` by finitely many polynomials `v i`.
If a maximal minor of the Jacobian matrix of the `v i` does not lie in a prime ideal `q` of `S`,
then the local ring of `S` at `q` is regular.

## Main results

* `MvPolynomial.isRegularLocalRing_localization_of_det_pderiv_notMem`

## References

* [Stacks Project, Tag 00T7](https://stacks.math.columbia.edu/tag/00T7)

## Tags

Jacobian criterion, regular local ring
-/

public section

open MvPolynomial Algebra

/-- If the localization of `S` at an element `h` is a regular ring, then so is the local ring of `S`
at every prime ideal which does not contain `h`. -/
theorem IsRegularLocalRing.localization_atPrime_of_away {S : Type*} [CommRing S] (h : S)
    [IsRegularRing (Localization.Away h)] (q : Ideal S) [q.IsPrime] (hq : h ∉ q) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  let T := Localization.Away h
  have hd : Disjoint (Submonoid.powers h : Set S) (q : Set S) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hq (Ideal.IsPrime.mem_of_pow_mem ‹_› n hn)
  let q' : Ideal T := q.map (algebraMap _ T)
  have hq' : q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers h) T q ‹_› hd
  have hcomap : q'.under S = q := IsLocalization.under_map_of_isPrime_disjoint (.powers h) T ‹_› hd
  have : IsLocalization.AtPrime (Localization.AtPrime q') q := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (.powers h)
      (Localization.AtPrime q') q'
    exact hcomap.symm
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv q.primeCompl
    (Localization.AtPrime q') (Localization.AtPrime q)).toRingEquiv

namespace MvPolynomial

variable {k : Type*} [Field k] {σ ι : Type*} [Finite σ] [Fintype ι] [DecidableEq ι]

/-- **The Jacobian criterion**: if the minor of the Jacobian matrix with the variables `a i` does
not lie in the prime ideal `q`, the quotient by the polynomials `v i` is regular at `q`. -/
theorem isRegularLocalRing_localization_of_det_pderiv_notMem (v : ι → MvPolynomial σ k)
    (a : ι → σ) (ha : Function.Injective a)
    (q : Ideal (MvPolynomial σ k ⧸ Ideal.span (Set.range v))) [q.IsPrime]
    (hq : Ideal.Quotient.mk _ (Matrix.of fun i j ↦ pderiv (a i) (v j)).det ∉ q) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  let P := PreSubmersivePresentation.naive (R := k) (v := v) a ha
  have hP : P.jacobian = Ideal.Quotient.mk _ (Matrix.of fun i j ↦ pderiv (a i) (v j)).det := by
    rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    have : P.jacobiMatrix = Matrix.of fun i j ↦ pderiv (a i) (v j) := by
      ext1 i j
      exact P.jacobiMatrix_apply i j
    exact congrArg (fun M : Matrix ι ι _ ↦ algebraMap P.Ring _ M.det) this
  rw [← hP] at hq
  let T := Localization.Away P.jacobian
  let Q := PreSubmersivePresentation.localizationAway T P.jacobian
  have : IsStandardSmooth k T := by
    refine SubmersivePresentation.isStandardSmooth
      { toPreSubmersivePresentation := Q.comp P
        jacobian_isUnit := ?_ }
    rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    exact (IsLocalization.Away.algebraMap_isUnit _).mul (IsLocalization.Away.algebraMap_isUnit _)
  have : IsRegularRing T := DCAG.RingTheory.SmoothDescent.isRegularRing_of_smooth k T
  exact .localization_atPrime_of_away P.jacobian q hq

/-- The Jacobian criterion for a hypersurface: if a partial derivative of `f` does not lie in the
prime ideal `q`, the hypersurface `f = 0` is regular at `q`. -/
theorem isRegularLocalRing_localization_of_pderiv_notMem (f : MvPolynomial σ k) (a : σ)
    (q : Ideal (MvPolynomial σ k ⧸ Ideal.span {f})) [q.IsPrime]
    (hq : Ideal.Quotient.mk _ (pderiv a f) ∉ q) : IsRegularLocalRing (Localization.AtPrime q) := by
  have h : ({f} : Set (MvPolynomial σ k)) = Set.range fun _ : Fin 1 ↦ f := Set.range_const.symm
  revert q
  rw [h]
  intro q _ hq
  refine isRegularLocalRing_localization_of_det_pderiv_notMem (fun _ : Fin 1 ↦ f) (fun _ ↦ a)
    (Function.injective_of_subsingleton _) q ?_
  rwa [Matrix.det_fin_one]

end MvPolynomial
