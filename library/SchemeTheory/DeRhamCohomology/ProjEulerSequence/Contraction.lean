/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjEulerSequence/Contraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Away
public import SchemeTheory.Divisors.ProjClosedSubschemeKernel

/-!
# Multiplication by a homogeneous element on twisting sheaves

Let `𝒮` be a graded ring. A homogeneous element of degree `k` gives a morphism `𝒪(d) ⟶ 𝒪(k + d)` on
`Proj 𝒮`, for every integer `d`.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistMulLeftInt`: multiplication by a homogeneous
  element `a` of degree `k`, as a morphism `𝒪_{Proj 𝒮}(d) ⟶ 𝒪_{Proj 𝒮}(k + d)` of twisting sheaves,
  for an arbitrary integer degree `d`.

## Main results

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistMulLeftInt_apply`: multiplication by `a` acts on a
  section of `𝒪(d)` fibrewise, as the localization of multiplication by `a` at each homogeneous
  prime.

## References

* [Stacks Project, Tag 0FMH](https://stacks.math.columbia.edu/tag/0FMH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u w

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- Multiplication by a homogeneous element `a` of degree `k`, as a morphism
`𝒪_{Proj 𝒮}(d) ⟶ 𝒪_{Proj 𝒮}(k + d)` of twisting sheaves, for an arbitrary integer degree `d`. -/
def twistMulLeftInt {k : ℕ} (a : 𝒮 k) (d : ℤ) :
    twistingSheaf 𝒮 d ⟶ twistingSheaf 𝒮 ((k : ℤ) + d) :=
  DCAG.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafMap 𝒮
    (twistGrading (S := S) 𝒮 d) (twistGrading (S := S) 𝒮 ((k : ℤ) + d))
    (LinearMap.mulLeft S (a : S)) <| by
      intro j x hx
      have h := mul_mem_integerGrading 𝒮 a.2 (j := j + d) hx
      have he : (k : ℤ) + (j + d) = j + ((k : ℤ) + d) := by ring
      rw [he] at h
      exact h

/-- Multiplication by `a` acts on a section of `𝒪(d)` fibrewise, as the localization of
multiplication by `a` at each homogeneous prime. -/
theorem twistMulLeftInt_apply {k : ℕ} (a : 𝒮 k) (d : ℤ)
    (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ) (s : (twistingSheaf 𝒮 d).val.obj U)
    (x : U.unop) :
    ((twistMulLeftInt 𝒮 a d).val.app U s).1 x =
      LocalizedModule.map x.1.asHomogeneousIdeal.toIdeal.primeCompl
        (LinearMap.mulLeft S (a : S)) (s.1 x) :=
  rfl

end AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace DCAG.AlgebraicGeometry.ProjEulerSequence

universe u

open DCAG.AlgebraicGeometry.ProjPolyChart

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The homogeneous ideal of a point of `Proj R[T₀, …, Tₙ]` is prime. -/
local instance (x : ProjectiveSpectrum.top (polyGrading R n)) :
    x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

end DCAG.AlgebraicGeometry.ProjEulerSequence
