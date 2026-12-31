/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistChartLocality/ChartBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.DegreeOneFree
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.SectionsAlgebra

/-!
# The extension of scalars of the chart comparison in degree one

Let `ψ : 𝒜 →+*ᵍ ℬ` be a homomorphism of graded rings and `f ∈ 𝒜 1`. The map

`𝒜(n)₍f₎ ⟶ ℬ(n)₍ψ f₎`,  `m / f ^ k ↦ ψ m / (ψ f) ^ k`,

becomes an isomorphism after extension of scalars to `ℬ₍ψ f₎`.

## Main results

* `DCAG.AlgebraicGeometry.TwistChartDegreeOne.bijective_of_basis_unit`: A linear map out of an
  extension of scalars that sends a basis with one element to a basis with one element is bijective.
* `DCAG.AlgebraicGeometry.TwistChartDegreeOne.twistDegreeZeroMap_twistGen`: The map
  `twistDegreeZeroMap` sends the generator `f ^ t` to the generator `(ψ f) ^ t`.
* `DCAG.AlgebraicGeometry.TwistChartDegreeOne.isIso_of_tmul_eq_twistDegreeZeroMap`: The coefficient
  extension of the chart comparison is invertible, for `f` homogeneous of degree one.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
-/

@[expose] public noncomputable section

open CategoryTheory HomogeneousLocalization AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTwistChain DCAG.AlgebraicGeometry.TwistChartLocality
open scoped ChangeOfRings TensorProduct

namespace DCAG.AlgebraicGeometry.TwistChartDegreeOne

/-! ### The abstract step -/

section Abstract

universe u₁ u₂ u₃ u₄

variable {P : Type u₁} {Q : Type u₂} {M : Type u₃} {N : Type u₄}
  [CommRing P] [CommRing Q] [Algebra P Q]
  [AddCommGroup M] [Module P M] [AddCommGroup N] [Module Q N]

/-- A linear map out of an extension of scalars that sends a basis with one element to a basis with
one element is bijective. -/
theorem bijective_of_basis_unit (bM : Module.Basis Unit P M)
    (bN : Module.Basis Unit Q N) (e : TensorProduct P Q M →ₗ[Q] N)
    (he : e ((1 : Q) ⊗ₜ[P] bM ()) = bN ()) :
    Function.Bijective e := by
  have hb : ((bM.baseChange Q).equiv bN (Equiv.refl Unit)).toLinearMap = e := by
    refine (bM.baseChange Q).ext fun i ↦ ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply,
      Module.Basis.baseChange_apply]
    cases i
    exact he.symm
  rw [← hb]
  exact ((bM.baseChange Q).equiv bN (Equiv.refl Unit)).bijective

end Abstract

/-! ### The comparison on the generators -/

section Graded

universe u v v'

variable {A B : Type u} {R : Type v} {R' : Type v'}
  [CommRing A] [CommRing B] [CommRing R] [CommRing R'] [Algebra R A] [Algebra R' B]
  (𝒜 : ℕ → Submodule R A) (ℬ : ℕ → Submodule R' B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {f : A}

/-- The map `twistDegreeZeroMap` sends the generator `f ^ t` to the generator `(ψ f) ^ t`. -/
theorem twistDegreeZeroMap_twistGen (ψ : 𝒜 →+*ᵍ ℬ) (hf : f ∈ 𝒜 1) (t : ℤ) :
    twistDegreeZeroMap 𝒜 ℬ ψ f t (twistGen 𝒜 hf t) =
      twistGen ℬ (mem_of_mem 𝒜 ℬ ψ hf) t := by
  rw [twistGen, twistGen, twistDegreeZeroMap_degreeZeroFraction]
  exact Subtype.ext (congrArg
    (fun x ↦ LocalizedModule.mk x (⟨(ψ f) ^ denExp t, ⟨denExp t, rfl⟩⟩ :
      Submonoid.powers (ψ f))) (map_pow ψ f (numExp t)))

/-- The coefficient extension of the chart comparison is invertible, for `f` homogeneous of degree
one. -/
theorem isIso_of_tmul_eq_twistDegreeZeroMap (ψ : 𝒜 →+*ᵍ ℬ) (hf : f ∈ 𝒜 1) (t : ℤ)
    (e : (ModuleCat.extendScalars (Away.map ψ f)).obj
          (ModuleCat.of (Away 𝒜 f)
            (GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 t) f)) ⟶
        ModuleCat.of (Away ℬ (ψ f))
          (GradedModuleDegreeZeroLocalization ℬ (twistGrading (S := B) ℬ t) (ψ f)))
    (he : ∀ z : GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 t) f,
      e ((1 : Away ℬ (ψ f)) ⊗ₜ[Away 𝒜 f, Away.map ψ f] z) =
        twistDegreeZeroMap 𝒜 ℬ ψ f t z) :
    IsIso e := by
  let _ : Algebra (Away 𝒜 f) (Away ℬ (ψ f)) := (Away.map ψ f).toAlgebra
  refine (ConcreteCategory.isIso_iff_bijective e).mpr ?_
  refine bijective_of_basis_unit (twistDegreeZeroBasis 𝒜 hf t)
    (twistDegreeZeroBasis ℬ (mem_of_mem 𝒜 ℬ ψ hf) t) (ModuleCat.Hom.hom e) ?_
  rw [twistDegreeZeroBasis_apply, twistDegreeZeroBasis_apply]
  exact (he _).trans (twistDegreeZeroMap_twistGen 𝒜 ℬ ψ hf t)

end Graded

end DCAG.AlgebraicGeometry.TwistChartDegreeOne
