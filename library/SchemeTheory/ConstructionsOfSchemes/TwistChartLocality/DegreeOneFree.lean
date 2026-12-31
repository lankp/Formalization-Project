/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistChartLocality/DegreeOneFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.Proj.LaurentAway
public import SchemeTheory.ConstructionsOfSchemes.TwistAwayBridge.Basic

/-!
# The twist of a degree-one standard chart is free of rank one

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring and let `f ∈ 𝒜 1`. The localization in degree zero of the
twist `A(t)` at `f`, which is the module of sections of `𝒪(t)` over `D₊(f)`, is free of rank one
over `A₍f₎` on `f ^ t`, for every integer `t`.

## Main definitions

* `DCAG.AlgebraicGeometry.TwistChartDegreeOne.numExp` and
  `DCAG.AlgebraicGeometry.TwistChartDegreeOne.denExp`: the two natural exponents writing the integer
  power `f ^ t` as a fraction `f ^ a / f ^ b`.
* `DCAG.AlgebraicGeometry.TwistChartDegreeOne.twistGen`: The generator of the chart sections of the
  `t`-th twist, the homogeneous fraction `f ^ a / f ^ b` with `a - b = t`.
* `DCAG.AlgebraicGeometry.TwistChartDegreeOne.twistAwayBasis` and
  `DCAG.AlgebraicGeometry.TwistChartDegreeOne.twistDegreeZeroBasis`: the basis with one element of
  `A[1/f]_t` and of `A(t)₍f₎`.

## Main results

* `DCAG.AlgebraicGeometry.TwistChartDegreeOne.span_range_const_eq_twistAway`: For `f` of degree one,
  `f ^ t` generates the part of degree `t` of `A[1/f]`.
* `DCAG.AlgebraicGeometry.TwistChartDegreeOne.twistDegreeZeroBasis_apply`: The basis vector of the
  chart-sections model is the generator.

## References

* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
* [Stacks Project, Tag 01ML](https://stacks.math.columbia.edu/tag/01ML)
* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
-/

@[expose] public noncomputable section

open HomogeneousLocalization AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.GradedLaurent DCAG.ProjStandardOpenBaseChange
open DCAG.AlgebraicGeometry.TwistAwayBridge

namespace DCAG.AlgebraicGeometry.TwistChartDegreeOne

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {f : A}

/-! ### The generator as a fraction -/

/-- The denominator exponent writing the integer power `f ^ t` as a fraction of natural powers:
it is `-t` for a negative `t` and `0` otherwise. -/
def denExp (t : ℤ) : ℕ := (-t).toNat

/-- The numerator exponent writing the integer power `f ^ t` as a fraction of natural powers:
it is `t` for a nonnegative `t` and `0` otherwise. -/
def numExp (t : ℤ) : ℕ := (t + (-t).toNat).toNat

/-- The two exponents differ by `t`. -/
theorem numExp_eq (t : ℤ) : (numExp t : ℤ) = t + denExp t := by
  simp only [numExp, denExp]
  lia

/-- The integer power `f ^ t` of the inverted element, as a single fraction. -/
theorem coe_awayUnit_zpow_eq_mk_exp (f : A) (t : ℤ) :
    ((awayUnit f ^ t : (Localization.Away f)ˣ) : Localization.Away f) =
      Localization.mk (f ^ numExp t)
        ⟨f ^ denExp t, Submonoid.pow_mem _ (Submonoid.mem_powers f) (denExp t)⟩ :=
  coe_awayUnit_zpow_eq_mk f (numExp_eq t)

/-- For `f` of degree one, `f ^ a` has in the `t`-th twist the degree of `f ^ b`. -/
theorem pow_numExp_mem_twistGrading (hf : f ∈ 𝒜 1) (t : ℤ) :
    f ^ numExp t ∈ twistGrading (S := A) 𝒜 t (denExp t • (1 : ℤ)) := by
  have h : (denExp t • (1 : ℤ)) + t = (numExp t : ℤ) := by
    rw [nsmul_eq_mul, mul_one, numExp_eq]; ring
  rw [twistGrading_apply, h, integerGrading_natCast, mem_homogeneousSubmodule]
  simpa using SetLike.pow_mem_graded (numExp t) hf

/-- The generator of the chart sections of the `t`-th twist, the homogeneous fraction `f ^ a / f ^
b` with `a - b = t`. -/
def twistGen (hf : f ∈ 𝒜 1) (t : ℤ) :
    GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 t) f :=
  degreeZeroFraction 𝒜 (twistGrading (S := A) 𝒜 t) hf (denExp t) (f ^ numExp t)
    (pow_numExp_mem_twistGrading 𝒜 hf t)

/-- The generator corresponds to the integer power `f ^ t`. -/
theorem twistAwayEquiv_twistGen (hf : f ∈ 𝒜 1) (t : ℤ) :
    ((twistAwayEquiv 𝒜 hf t (twistGen 𝒜 hf t) : twistAway 𝒜 f 1 t) : Localization.Away f) =
      ((awayUnit f ^ t : (Localization.Away f)ˣ) : Localization.Away f) := by
  rw [twistAwayEquiv_apply_val, coe_awayUnit_zpow_eq_mk_exp]
  exact localizedAwayEquiv_mk f (f ^ numExp t) _

/-! ### The rank-one basis -/

/-- For `f` of degree one, `f ^ t` generates the part of degree `t` of `A[1/f]`. -/
theorem span_range_const_eq_twistAway (hf : f ∈ 𝒜 1) (t : ℤ) :
    Submodule.span (Away 𝒜 f) (Set.range fun _ : Unit ↦
        ((awayUnit f ^ t : (Localization.Away f)ˣ) : Localization.Away f)) =
      twistAway 𝒜 f 1 t := by
  have h := twistAway_eq_span_zpow 𝒜 hf t
  rw [Nat.cast_one, mul_one] at h
  rw [Set.range_const, h]

/-- The integer power `f ^ t` is linearly independent over the degree-zero localization, as a
one-element family. -/
theorem linearIndependent_const_awayUnit_zpow (hf : f ∈ 𝒜 1) (t : ℤ) :
    LinearIndependent (Away 𝒜 f) (fun _ : Unit ↦
      ((awayUnit f ^ t : (Localization.Away f)ˣ) : Localization.Away f)) := by
  have h := (linearIndependent_coe_awayUnit_zpow 𝒜 hf one_ne_zero).comp
    (fun _ : Unit ↦ t) (fun _ _ _ ↦ Subsingleton.elim _ _)
  simpa [Function.comp_def] using h

/-- The `t`-th degree part of `A[1/f]` is free of rank one on `f ^ t`, for `f` homogeneous of degree
one. -/
def twistAwayBasis (hf : f ∈ 𝒜 1) (t : ℤ) :
    Module.Basis Unit (Away 𝒜 f) (twistAway 𝒜 f 1 t) :=
  (Module.Basis.span (linearIndependent_const_awayUnit_zpow 𝒜 hf t)).map
    (LinearEquiv.ofEq _ _ (span_range_const_eq_twistAway 𝒜 hf t))

/-- The basis vector of the base-change model is the integer power `f ^ t`. -/
theorem twistAwayBasis_apply (hf : f ∈ 𝒜 1) (t : ℤ) (u : Unit) :
    ((twistAwayBasis 𝒜 hf t u : twistAway 𝒜 f 1 t) : Localization.Away f) =
      ((awayUnit f ^ t : (Localization.Away f)ˣ) : Localization.Away f) := by
  rw [twistAwayBasis, Module.Basis.map_apply]
  exact congrArg Subtype.val
    (Module.Basis.span_apply (linearIndependent_const_awayUnit_zpow 𝒜 hf t) u)

/-- The chart sections of the `t`-th twist are free of rank one on the generator, for `f`
homogeneous of degree one: the basis of the base-change model, transported along the identification
of the two models. -/
def twistDegreeZeroBasis (hf : f ∈ 𝒜 1) (t : ℤ) :
    Module.Basis Unit (Away 𝒜 f)
      (GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 t) f) :=
  (twistAwayBasis 𝒜 hf t).map (twistAwayEquiv 𝒜 hf t).symm

/-- The basis vector of the chart-sections model is the generator. -/
theorem twistDegreeZeroBasis_apply (hf : f ∈ 𝒜 1) (t : ℤ) (u : Unit) :
    twistDegreeZeroBasis 𝒜 hf t u = twistGen 𝒜 hf t := by
  rw [twistDegreeZeroBasis, Module.Basis.map_apply]
  refine (twistAwayEquiv 𝒜 hf t).symm_apply_eq.mpr (Subtype.ext ?_)
  rw [twistAwayEquiv_twistGen, twistAwayBasis_apply]

end DCAG.AlgebraicGeometry.TwistChartDegreeOne
