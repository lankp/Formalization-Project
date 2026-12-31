/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/InseparableGenusChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import SchemeTheory.AlgebraicCurves.GenusCurve.Basic
public import SchemeTheory.AlgebraicCurves.GenusCurve.CohomologyComparison
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.ZeroTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Comparison
public import SchemeTheory.CohomologyOfSchemes.SerreComputation
public import SchemeTheory.AlgebraicCurves.PlaneCurveGenus
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import SchemeTheory.Divisors.CodimOneSubscheme.ProjHeightOne
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.KrullDimension.Module
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
public import SchemeTheory.Divisors.AssociatedPoints.Embedded
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.EmbeddedCharacterization
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PropertiesOfSchemes.Serre
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import Preliminaries.ModulesOnSites.Sheaf.FlatIdealTorsionFree
public import Preliminaries.Topology.Dimension.Equidimensional
public import SchemeTheory.Divisors.ProjChartKernel.Localization
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Smooth
public import SchemeTheory.ConstructionsOfSchemes.ProjQuotientChartIdeal.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.Dimension.Basic
public import SchemeTheory.Varieties.Curve.Defs
public import Preliminaries.CommutativeAlgebra.RatFuncIntDegree
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The plane cubic `T₁²T₀ - T₂³ + aT₀³`

The plane cubic with equation `F = T₁²T₀ - T₂³ + aT₀³` over a field `k` of characteristic three in
which `a` is not a cube is the example of [Stacks, Tag 0CD1] of a regular projective curve of genus
one with a purely inseparable morphism to the projective line.  This file contains the equation.

## Main definitions

* `DCAG.Curves.InseparableGenus.planeCubic`: the polynomial `F`.

## Main results

* `DCAG.Curves.InseparableGenus.planeCubic_isHomogeneous`: `F` is homogeneous of degree three.
* `DCAG.Curves.InseparableGenus.planeCubic_irreducible`: `F` is irreducible.
* `DCAG.Curves.InseparableGenus.zmodThree_ratFuncX_not_cube`: the indeterminate of `𝔽₃(t)` is not
  a cube.

## References

* [Stacks Project, Tag 0CD1](https://stacks.math.columbia.edu/tag/0CD1)
-/

@[expose] public noncomputable section

universe u

namespace DCAG.Curves.InseparableGenus

/-! ### The indeterminate of `𝔽₃(t)` -/

/-- The indeterminate of `𝔽₃(t)` is not a cube: its degree is not divisible by three. -/
theorem zmodThree_ratFuncX_not_cube (b : RatFunc (ZMod 3)) : b ^ 3 ≠ RatFunc.X := by
  intro h
  have hd := congrArg RatFunc.intDegree h
  rw [ratFunc_intDegree_pow, RatFunc.intDegree_X] at hd
  lia

/-! ### The equation of the plane curve -/

/-- The homogeneous polynomial `F = T₁²T₀ - T₂³ + aT₀³` of [Stacks, Tag 0CD1]. -/
def planeCubic (k : Type u) [CommRing k] (a : k) : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 - MvPolynomial.X 2 ^ 3 +
    MvPolynomial.C a * MvPolynomial.X 0 ^ 3

/-- The polynomial `T₁²T₀ - T₂³ + aT₀³` is homogeneous of degree three. -/
theorem planeCubic_isHomogeneous (k : Type u) [CommRing k] (a : k) :
    (planeCubic k a).IsHomogeneous 3 :=
  (((MvPolynomial.isHomogeneous_X_pow (R := k) 1 2).mul
      (MvPolynomial.isHomogeneous_X (R := k) 0)).sub
    (MvPolynomial.isHomogeneous_X_pow (R := k) 2 3)).add
      ((MvPolynomial.isHomogeneous_X_pow (R := k) 0 3).C_mul a)

/-- The polynomial `T₁²T₀ - T₂³ + aT₀³` is not zero: its value at `(0, 0, 1)` is `-1`. -/
theorem planeCubic_ne_zero (k : Type u) [CommRing k] [Nontrivial k] (a : k) :
    planeCubic k a ≠ 0 := by
  intro h
  simpa [planeCubic] using
    congrArg (MvPolynomial.eval fun j : Fin 3 ↦ if j = 2 then (1 : k) else 0) h

/-! ### Irreducibility of the equation -/

/-- Eisenstein's criterion for `Y ^ n - c`: if a prime `p` divides `c` and `p ^ 2` does not, then
`Y ^ n - c` is irreducible. -/
private theorem irreducible_X_pow_sub_C_of_prime_dvd_notDvd_sq
    {R : Type u} [CommRing R] [IsDomain R] {p c : R}
    (hp : Prime p) (hdvd : p ∣ c) (hsq : ¬ p ^ 2 ∣ c) {n : ℕ} (hn : 0 < n) :
    Irreducible (Polynomial.X ^ n - Polynomial.C c) := by
  have hm : (Polynomial.X ^ n - Polynomial.C c).Monic := Polynomial.monic_X_pow_sub_C c hn.ne'
  have hP : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  refine Polynomial.IsEisensteinAt.irreducible (𝓟 := Ideal.span {p})
    (hm.isEisensteinAt_of_mem_of_notMem hP.ne_top ?_ ?_) hP hm.isPrimitive (by simpa using hn)
  · intro m hmn
    rw [Polynomial.natDegree_X_pow_sub_C] at hmn
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa [Polynomial.coeff_X_pow, hn.ne', hn.ne, Ideal.mem_span_singleton]
        using dvd_neg.mpr hdvd
    · simp [Polynomial.coeff_X_pow, Nat.ne_of_lt hmn, Polynomial.coeff_C, hm0]
  · simpa [Ideal.span_singleton_pow, Polynomial.coeff_X_pow, hn.ne', hn.ne,
      Ideal.mem_span_singleton]
      using (not_congr (dvd_neg : p ^ 2 ∣ -c ↔ p ^ 2 ∣ c)).mpr hsq

/-- The polynomial `S₀²S₁ + aS₁³` is not divisible by `S₁²`. -/
private theorem X_one_sq_notDvd (k : Type u) [Field k] (a : k) :
    ¬ (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 ∣
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 1 ^ 3 := by
  rintro ⟨q, hq⟩
  have h : (MvPolynomial.X (R := k) (0 : Fin 2)) ^ 2 +
      MvPolynomial.C a * MvPolynomial.X 1 ^ 2 = MvPolynomial.X 1 * q :=
    mul_left_cancel₀ (MvPolynomial.X_ne_zero (1 : Fin 2)) (by linear_combination hq)
  simpa using congrArg (MvPolynomial.eval fun j : Fin 2 ↦ if j = 0 then (1 : k) else 0) h

/-- As a polynomial in `T₂`, up to sign, `T₁²T₀ - T₂³ + aT₀³` is `T₂³ - (S₀²S₁ + aS₁³)` with
`S₀ = T₁` and `S₁ = T₀`. -/
private theorem finSuccEquiv_renameEquiv_neg_planeCubic (k : Type u) [CommRing k] (a : k) :
    MvPolynomial.finSuccEquiv k 2
        (MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 3) 2) (-planeCubic k a)) =
      Polynomial.X ^ 3 - Polynomial.C (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.C a * MvPolynomial.X 1 ^ 3) := by
  have h : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have h₁ : MvPolynomial.finSuccEquiv k 2 (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) :=
    MvPolynomial.finSuccEquiv_X_succ (j := 0)
  have h₂ : MvPolynomial.finSuccEquiv k 2 (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) :=
    MvPolynomial.finSuccEquiv_X_succ (j := 1)
  have hC : MvPolynomial.finSuccEquiv k 2 (MvPolynomial.C a) =
      Polynomial.C (MvPolynomial.C a) := by
    simp [MvPolynomial.finSuccEquiv_apply]
  simp only [planeCubic, map_neg, map_add, map_sub, map_mul, map_pow,
    MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, MvPolynomial.rename_C, Equiv.swap_apply_left, Equiv.swap_apply_right,
    h, h₁, h₂, hC, MvPolynomial.finSuccEquiv_X_zero]
  ring

/-- The polynomial `T₁²T₀ - T₂³ + aT₀³` over a field is irreducible, by Eisenstein's criterion at
`T₀` for the polynomial in `T₂`. -/
theorem planeCubic_irreducible (k : Type u) [Field k] (a : k) :
    Irreducible (planeCubic k a) := by
  let e := (MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 3) 2)).trans
    (MvPolynomial.finSuccEquiv k 2)
  have h : e (-planeCubic k a) = _ := finSuccEquiv_renameEquiv_neg_planeCubic k a
  rw [← (Associated.refl (planeCubic k a)).neg_left.irreducible_iff,
    ← MulEquiv.irreducible_iff e, h]
  exact irreducible_X_pow_sub_C_of_prime_dvd_notDvd_sq
    (p := (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) MvPolynomial.X_prime
    ⟨MvPolynomial.X 0 ^ 2 + MvPolynomial.C a * MvPolynomial.X 1 ^ 2, by ring⟩
    (X_one_sq_notDvd k a) (by decide)

end DCAG.Curves.InseparableGenus

end
