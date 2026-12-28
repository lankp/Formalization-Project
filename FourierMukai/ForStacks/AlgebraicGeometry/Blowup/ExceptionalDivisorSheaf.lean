/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorSheaf.Operations
public import StacksFrontier.AlgebraicGeometry.Blowup.ProjectiveSpaceEmbeddingTwist
public import StacksFrontier.AlgebraicGeometry.Properties.Regular
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorIdeal.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorIdeal.Integral
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorSheaf.Multiples
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Regular
import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# The sheaves of the multiples of the exceptional divisor of an affine blowup

## Main results

* `Stacks.Blowup.nonempty_divisorSheaf_zsmul_iso`: on the blowup `X` of $\operatorname{Spec} R$ in
  an ideal, if `X` is regular and its exceptional divisor `E` is integral, then
  $\mathcal{O}_X(-mE) \cong \mathcal{O}_X(m)$ for the twists of the blowup.

## References

* [Stacks Project, Tag 02NS](https://stacks.math.columbia.edu/tag/02NS)
-/

public section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.SheafOfModules

universe u

namespace Stacks.Blowup

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- On a regular scheme every Weil divisor is locally principal. -/
private theorem isLocallyPrincipal_of_isRegular {X : Scheme.{u}} [IsNormal X]
    [IsLocallyNoetherian X] (hX : AlgebraicGeometry.IsRegular X) {D : AlgebraicCycle X ℤ}
    (hD : D.IsWeilDivisor) : D.IsLocallyPrincipal := fun x ↦ by
  have := (((isRegular_tfae X).out 1 2 rfl rfl).1 hX).2 x
  have := IsRegularLocalRing.uniqueFactorizationMonoid (X.presheaf.stalk x)
  exact hD.exists_isLocalEquation_one x

/-- The classes of the sheaves of the multiples of a divisor on a regular scheme are the multiples
of the class of its sheaf. -/
private theorem nonempty_divisorSheaf_zsmul_iso_of_additive {X : Scheme.{u}} [IsNormal X]
    [IsLocallyNoetherian X] (hX : AlgebraicGeometry.IsRegular X) {D : AlgebraicCycle X ℤ}
    (hD : D.IsWeilDivisor) {T : ℤ → X.Modules}
    (hT : ∀ m, Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (T m))
    (hadd : ∀ m m', X.picardClass (T (m + m')) (hT _) =
      X.picardClass (T m) (hT m) + X.picardClass (T m') (hT m'))
    (h1 : Nonempty (divisorSheaf D ≅ T 1)) (m : ℤ) : Nonempty (divisorSheaf (m • D) ≅ T m) := by
  have hw (k : ℤ) : (k • D).IsWeilDivisor := fun x hx ↦ hD fun h ↦ hx (by simp [h])
  have hp (k : ℤ) := isLocallyPrincipal_of_isRegular hX (hw k)
  have hinv (k : ℤ) : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf
      (divisorSheaf (k • D)) :=
    (hp k).isInvertible_divisorSheaf
  let f : ℤ →+ X.picardGroup := .mk' (fun k ↦ X.picardClass _ (hinv k)) fun k l ↦ by
    have := hinv k
    have := hinv l
    refine ((X.picardClass_eq_iff _ _ _ _).2 ?_).trans (X.picardClass_tensorSheaf _ _ (hinv k)
      (hinv l) (isInvertible_tensorSheaf X.presheaf X.ringCatIsSheaf _ _)).symm
    obtain ⟨e⟩ := nonempty_tensor_divisorSheaf_iso (hp k) (hp l)
    exact ⟨eqToIso (by rw [add_smul]) ≪≫ e.symm⟩
  let g : ℤ →+ X.picardGroup := .mk' (fun k ↦ X.picardClass _ (hT k)) hadd
  have hfg : f = g := AddMonoidHom.ext_int ((X.picardClass_eq_iff _ _ _ _).2
    (h1.map fun e ↦ eqToIso (by rw [one_smul]) ≪≫ e))
  exact (X.picardClass_eq_iff _ _ _ _).1 (DFunLike.congr_fun hfg m)

open scoped Classical in
/-- Let `X` be the blowup of $\operatorname{Spec} R$ in an ideal, and suppose that `X` is regular
and that its exceptional divisor `E` is integral, with generic point of codimension one.  Then
$\mathcal{O}_X(-mE) \cong \mathcal{O}_X(m)$. -/
theorem nonempty_divisorSheaf_zsmul_iso [IsNormal (blowUpSpec I)]
    [IsLocallyNoetherian (blowUpSpec I)] (hX : AlgebraicGeometry.IsRegular (blowUpSpec I))
    {E : (blowUpSpec I).IdealSheafData} [IsIntegral E.subscheme]
    (hE : E = (Scheme.IdealSheafData.ofIdealTop
      (Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom I)).comap (toSpec I))
    (h1 : coheight (E.subschemeι (genericPoint E.subscheme)) = 1) (m : ℤ) :
    Nonempty (divisorSheaf (m • -Function.locallyFinsuppWithin.single
      (E.subschemeι (genericPoint E.subscheme)) (1 : ℤ)) ≅ twistingSheaf (reesGrading I) m) := by
  let e := E.subschemeι (genericPoint E.subscheme)
  let D : AlgebraicCycle (blowUpSpec I) ℤ := -Function.locallyFinsuppWithin.single e (1 : ℤ)
  have hD : D.IsWeilDivisor := fun x hx ↦ by
    by_contra h
    exact hx (by simp [D, show x ≠ e from fun h' ↦ h (h' ▸ h1)])
  refine nonempty_divisorSheaf_zsmul_iso_of_additive hX hD (isInvertible_blowUpTwist I)
    (twistPicardClass_add I) ?_ m
  obtain ⟨φ⟩ := nonempty_idealSheafOfModules_divisorIdeal_iso (D := D)
    (neg_nonpos.2 (Function.locallyFinsuppWithin.single_nonneg.2 zero_le_one))
  exact ⟨φ.symm ≪≫ eqToIso (congrArg Stacks.Divisors.idealSheafOfModules
    ((divisorIdeal_neg_single E h1).trans hE)) ≪≫
      (twistOneIsoExceptionalIdealSheafOfIdealTop I).symm⟩

end Stacks.Blowup
