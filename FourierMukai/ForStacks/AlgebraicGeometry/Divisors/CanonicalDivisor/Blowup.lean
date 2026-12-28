/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Defs
public import StacksFrontier.AlgebraicGeometry.Blowup.ExceptionalTwistSequence
import FourierMukai.ForStacks.AlgebraicGeometry.Blowup.CanonicalDegree
import FourierMukai.ForStacks.AlgebraicGeometry.Blowup.ClosedPoint
import FourierMukai.ForStacks.AlgebraicGeometry.Blowup.ExceptionalDivisorSheaf
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.DivisorSheaf
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Dualizing
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.RegularConnected
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Codimension

/-!
# The canonical divisor of the blowup of a regular local ring in its closed point

Let `R` be a regular local ring of dimension $n + 1 \geq 2$, let
$b \colon X \to \operatorname{Spec} R$ be the blowup of the closed point, and `E` its exceptional
divisor.  If a rational section defines the canonical divisor $0$ on $\operatorname{Spec} R$, then
it defines $K_X = nE$.

## Main results

* `Stacks.Blowup.canonicalDivisor_toSpec_maximalIdeal`: $K_X = nE$.
* `Stacks.Blowup.canonicalDivisor_toSpec_maximalIdeal_apply`: the coefficient at a point of
  codimension one.

## References

* [Har77] R. Hartshorne, *Algebraic geometry*, Exercise II.8.5.
* [Kol13] J. Kollár, *Singularities of the minimal model program*, 2.10.
* [Stacks Project, Tag 0AA4](https://stacks.math.columbia.edu/tag/0AA4)

## Tags

canonical divisor, blowup, regular local ring, discrepancy
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing Order Stacks.Duality

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

namespace Stacks.Blowup

variable {R : Type u} [CommRing R]

/-- A point of the blowup over $V(I)$ lies on the exceptional divisor. -/
private theorem mem_range_subschemeι_of_le {I : Ideal R} {x : blowUpSpec I}
    (hx : I ≤ (toSpec I x).asIdeal) : x ∈ Set.range (exceptionalIdealData I).subschemeι := by
  rw [Scheme.IdealSheafData.range_subschemeι, exceptionalIdealData,
    Scheme.IdealSheafData.support_comap]
  change toSpec I x ∈ ((Scheme.IdealSheafData.ofIdealTop
    (I.comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom)).support : Set _)
  rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.mem_zeroLocus_iff]
  intro f hf h
  rw [basicOpen_eq_of_affine'] at h
  exact h (hx hf)

/-- A point of codimension one on an integral divisor is its generic point. -/
private theorem eq_genericPoint_of_mem_range {X : Scheme.{u}} {D : X.IdealSheafData}
    [IsIntegral D.subscheme] (h1 : coheight (D.subschemeι (genericPoint D.subscheme)) = 1) {x : X}
    (hx : x ∈ Set.range D.subschemeι) (hx1 : coheight x = 1) :
    x = D.subschemeι (genericPoint D.subscheme) := by
  obtain ⟨y, rfl⟩ := hx
  by_contra h
  have hs := (genericPoint_specializes y).map D.subschemeι.continuous
  have hlt : D.subschemeι y < D.subschemeι (genericPoint D.subscheme) :=
    lt_iff_le_not_ge.2 ⟨hs, fun h' ↦ h (Specializes.antisymm h' hs).eq⟩
  have := coheight_add_one_le hlt
  rw [h1, hx1] at this
  norm_num at this

/-- The generic point of an integral exceptional divisor has codimension one. -/
private theorem coheight_genericPoint_exceptionalIdealData {I : Ideal R}
    [IsLocallyNoetherian (blowUpSpec I)] [IsIntegral (exceptionalIdealData I).subscheme] :
    coheight ((exceptionalIdealData I).subschemeι
      (genericPoint (exceptionalIdealData I).subscheme)) = 1 := by
  have h := ringKrullDim_stalk_eq_one_of_isEffectiveCartierDivisor (exceptionalIdealData I)
    (isEffectiveCartierDivisor_exceptionalIdealData I)
    (genericPoint (exceptionalIdealData I).subscheme)
    ⟨⟨Set.univ, by rw [irreducibleComponents_eq_singleton]; rfl⟩, genericPoint_spec _⟩
  rw [ringKrullDim_stalk_eq_coheight] at h
  exact_mod_cast h

/-- A Weil divisor which vanishes outside an integral divisor `E` is a multiple of `E`. -/
private theorem exists_eq_zsmul_single {X : Scheme.{u}} {D : X.IdealSheafData}
    [IsIntegral D.subscheme] [DecidableEq X]
    (h1 : coheight (D.subschemeι (genericPoint D.subscheme)) = 1) {Z : AlgebraicCycle X ℤ}
    (hZ : Z.IsWeilDivisor) (h : ∀ x ∉ Set.range D.subschemeι, Z x = 0) :
    ∃ d : ℤ, Z = d • Function.locallyFinsuppWithin.single
      (D.subschemeι (genericPoint D.subscheme)) (1 : ℤ) := by
  refine ⟨Z (D.subschemeι (genericPoint D.subscheme)), ?_⟩
  ext x
  obtain rfl | hx := eq_or_ne x (D.subschemeι (genericPoint D.subscheme))
  · simp
  · have : Z x = 0 := by
      by_contra h0
      exact hx (eq_genericPoint_of_mem_range h1 (not_not.1 (mt (h x) h0)) (hZ h0))
    simp [this, hx]

variable [IsRegularLocalRing R] [IsNoetherian (blowUpSpec (maximalIdeal R))]
  [IsNormal (blowUpSpec (maximalIdeal R))] [IsNormal (Spec (CommRingCat.of R))]
  {ω : quasiCoherentDerivedCategory (Spec (CommRingCat.of R))}

open scoped Classical in
/-- Let `R` be a regular local ring of dimension $n + 1$ with $n > 0$, and
$b \colon X \to \operatorname{Spec} R$ the blowup of the closed point, with exceptional divisor `E`.
If a rational section of a dualizing complex of `R` defines the canonical divisor $0$ on
$\operatorname{Spec} R$, then it defines $K_X = nE$.

This is [Har77, Exercise II.8.5] for a point, over regular local rings. -/
theorem canonicalDivisor_toSpec_maximalIdeal {n : ℕ} (hn : 0 < n) (hR : ringKrullDim R = n + 1)
    [IsIntegral (exceptionalIdealData (maximalIdeal R)).subscheme]
    (hb : IsBirational (toSpec (maximalIdeal R))) (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) (hs : s.divisor hω = 0) :
    canonicalDivisor (toSpec (maximalIdeal R)) hb hω s =
      n • Function.locallyFinsuppWithin.single ((exceptionalIdealData (maximalIdeal R)).subschemeι
        (genericPoint (exceptionalIdealData (maximalIdeal R)).subscheme)) (1 : ℤ) := by
  have := IsRegularLocalRing.isDomain R
  have hm : maximalIdeal R ≠ ⊥ := fun h ↦ by
    have h0 := hR.symm.trans (ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.2 h))
    norm_cast at h0
  have := isIntegral_blowUpSpec hm
  have hX := isRegular_blowUpSpec_maximalIdeal hR
  have hE := coheight_genericPoint_exceptionalIdealData (I := maximalIdeal R)
  obtain ⟨d, hd⟩ := exists_eq_zsmul_single hE
    ((s.properShriek (toSpec (maximalIdeal R)) hb hω).isWeilDivisor_divisor
      (isDualizingComplex_properShriek _ ω hω)) fun x hx ↦
        (canonicalDivisor_apply _ hb hω s (mem_isoOpen_toSpec
          (mt mem_range_subschemeι_of_le hx))).trans (by simp [hs])
  obtain ⟨L, a, hL, ⟨e⟩⟩ := (isDualizingComplex_properShriek (toSpec (maximalIdeal R)) ω
    hω).exists_isInvertible_iso_shift hX
  obtain ⟨φ⟩ := (s.properShriek (toSpec (maximalIdeal R)) hb hω).nonempty_iso_divisorSheaf_divisor
    (isDualizingComplex_properShriek _ ω hω) hL e
  obtain ⟨ψ⟩ := nonempty_divisorSheaf_zsmul_iso (I := maximalIdeal R) hX
    (E := exceptionalIdealData (maximalIdeal R)) rfl hE (-d)
  have h := eq_neg_of_properShriek_toSpec_iso hn hR hω (e ≪≫ (shiftFunctor _ a).mapIso
    ((DerivedCategory.singleFunctor _ 0).mapIso
      (φ ≪≫ eqToIso (congrArg _ (by simpa using hd)) ≪≫ ψ)))
  rw [canonicalDivisor, hd, show d = n by linarith, natCast_zsmul]

open scoped Classical in
/-- Let `R` be a regular local ring of dimension $n + 1$ with $n > 0$, and
$b \colon X \to \operatorname{Spec} R$ the blowup of the closed point.  If a rational section of a
dualizing complex of `R` defines the canonical divisor $0$ on $\operatorname{Spec} R$, then the
canonical divisor which it defines on `X` has at a point of codimension one the coefficient `n` if
the point lies over the closed point, and $0$ otherwise. -/
theorem canonicalDivisor_toSpec_maximalIdeal_apply {n : ℕ} (hn : 0 < n)
    (hR : ringKrullDim R = n + 1) (hb : IsBirational (toSpec (maximalIdeal R)))
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) (hs : s.divisor hω = 0)
    {x : blowUpSpec (maximalIdeal R)} (hx : coheight x = 1) :
    canonicalDivisor (toSpec (maximalIdeal R)) hb hω s x =
      if toSpec (maximalIdeal R) x = closedPoint R then (n : ℤ) else 0 := by
  have := isIntegral_subscheme_exceptionalIdealData hR
  split_ifs with h
  · have hx' := mem_range_subschemeι_of_le (I := maximalIdeal R)
      (congrArg PrimeSpectrum.asIdeal h).ge
    rw [canonicalDivisor_toSpec_maximalIdeal hn hR hb hω s hs,
      eq_genericPoint_of_mem_range coheight_genericPoint_exceptionalIdealData hx' hx]
    simp
  · rw [canonicalDivisor_apply _ hb hω s (mem_isoOpen_toSpec fun h' ↦ h ?_), hs]
    · simp
    · exact PrimeSpectrum.ext ((maximalIdeal.isMaximal R).eq_of_le
        (PrimeSpectrum.isPrime _).ne_top h').symm

end Stacks.Blowup
