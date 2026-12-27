/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RelativelyNef.Basic

/-!
# Sums of relatively nef divisors and ample divisors

Let $h \colon V \to X$ be a proper morphism and let `V` be normal.  The degree on a curve in a fibre
of `h` is additive, so sums of `h`-nef divisors are `h`-nef.  The degree of an ample divisor on such
a curve is positive, so ample divisors are `h`-nef.

## Main results

* `AlgebraicGeometry.IsRelativelyNef.add`: sums of nef divisors.
* `AlgebraicGeometry.IsRatAmple.isRelativelyNef`: ample divisors.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 10.6.

## Tags

nef divisor, ample divisor, degree, curve
-/

public section

universe u

namespace AlgebraicGeometry

variable {V X : Scheme.{u}} [IsNormal V] [IsLocallyNoetherian V] {h : V ⟶ X} [IsProper h]
  {D D' : AlgebraicCycle V ℚ}

/-- **Remark 10.6** (`rem:klt-models-divisors`), sums of nef divisors.

Source statement: "Sums of $\rho$-nef divisors are $\rho$-nef." -/
@[paper Lan26m "rem:klt-models-divisors" "(sums of nef divisors)"]
theorem IsRelativelyNef.add (hD : IsRelativelyNef h D) (hD' : IsRelativelyNef h D') :
    IsRelativelyNef h (D + D') := by
  obtain ⟨n, E, hn, hE, hl⟩ := isRatCartier_iff_exists_isLocallyPrincipal.1 hD.1
  obtain ⟨n', E', hn', hE', hl'⟩ := isRatCartier_iff_exists_isLocallyPrincipal.1 hD'.1
  have := hl.isInvertible_divisorSheaf
  have := hl'.isInvertible_divisorSheaf
  have hF := (hl.nsmul n').add (hl'.nsmul n)
  have := hF.isInvertible_divisorSheaf
  have e : (n' • E + n • E').toRat = (n * n') • (D + D') := by
    ext x
    have h1 : (E x : ℚ) = n * D x := by simpa using DFunLike.congr_fun hE x
    have h2 : (E' x : ℚ) = n' * D' x := by simpa using DFunLike.congr_fun hE' x
    simp [h1, h2]
    ring
  refine (isRelativelyNef_iff h (Nat.mul_pos hn hn') e hF).2 fun w C i _ _ hC ↦ ?_
  rw [relativeCurveDegree_add h i hC.le hn hn' hl hl' rfl]
  exact add_nonneg ((isRelativelyNef_iff h hn hE hl).1 hD w C i ‹_› ‹_› hC)
    ((isRelativelyNef_iff h hn' hE' hl').1 hD' w C i ‹_› ‹_› hC)

/-- **Remark 10.6** (`rem:klt-models-divisors`), ample divisors are nef: the degree of the
restriction of an ample invertible module to a curve in a fibre is positive.

Source statement: "Moreover, $\rho$-ample divisors are $\rho$-nef. Indeed, the restriction of an
ample invertible module to a curve in a fiber is ample. [...] Hence, its degree is positive
[Stacks, Tag 0BEV]."

In the source, `X` is the spectrum of a local ring and $\rho$ is projective; it is enough that
`h` is proper. -/
@[paper Lan26m "rem:klt-models-divisors" "(ample divisors are nef)"]
theorem IsRatAmple.isRelativelyNef (hD : IsRatAmple D) (h : V ⟶ X) [IsProper h] :
    IsRelativelyNef h D := by
  obtain ⟨n, E, hn, hE, hl, _, hA⟩ := hD
  exact (isRelativelyNef_iff h hn hE hl).2 fun w C i _ _ hC ↦
    (relativeCurveDegree_pos h i hC.le hn hC hA).le

end AlgebraicGeometry
