/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjTwists/DegreeSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistSectionRing

/-!
# Homogeneous elements as global sections of the twists on Proj

Let `S` be a commutative ring with a nonnegative grading. A homogeneous element `a` of degree `n`
gives the global section of the twist `𝒪(n)` on `Proj(S)` with the value `a / 1` at every point.

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistSections.mem_twistGrading_zero`: A homogeneous element of degree
  `n` lies in the degree-zero piece of the `n`-th shift of the regular graded module.
* `DCAG.AlgebraicGeometry.ProjTwistSections.degreeSection_apply`: The value at a point of `Proj(S)`
  of the global section of `𝒪(n)` given by a homogeneous element `a` of degree `n` is the fraction
  `a / 1`.
* `DCAG.AlgebraicGeometry.ProjTwistSections.degreeSection_stalk`: The germ at a homogeneous prime of
  the global section of `𝒪(n)` given by a homogeneous element `a` of degree `n` is the fraction `a /
  1`.

## References

* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite DirectSum
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjStalkGlobalSections
open DCAG.GradedLocalization

namespace DCAG.AlgebraicGeometry.ProjTwistSections

universe u w

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

omit [GradedRing 𝒮] in
/-- A homogeneous element of degree `n` lies in the degree-zero piece of the `n`-th shift of
the regular graded module. -/
theorem mem_twistGrading_zero {n : ℕ} (a : 𝒮 n) :
    (a : S) ∈ twistGrading (S := S) 𝒮 (n : ℤ) 0 := by
  simp

/-- The value at a point of `Proj(S)` of the global section of `𝒪(n)` given by a homogeneous element
`a` of degree `n` is the fraction `a / 1`. -/
theorem degreeSection_apply (n : ℕ) (a : 𝒮 n)
    (x : (⊤ : Opens (ProjectiveSpectrum.top 𝒮))) :
    (AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection 𝒮 n a).1 x =
      LocalizedModule.mk (a : S) (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl) :=
  degreeZeroToGlobalSections_apply 𝒮 (twistGrading (S := S) 𝒮 (n : ℤ))
    ⟨(a : S), mem_twistGrading_zero 𝒮 a⟩ x

/-- The germ at a homogeneous prime of the global section of `𝒪(n)` given by a homogeneous element
`a` of degree `n` is the fraction `a / 1`. -/
theorem degreeSection_stalk (n : ℕ) (a : 𝒮 n) (x : ProjectiveSpectrum.top 𝒮) :
    ((associatedModuleSheafStalkEquiv 𝒮 (twistGrading (S := S) 𝒮 (n : ℤ)) x
      (associatedModuleSheafGerm 𝒮 (twistGrading (S := S) 𝒮 (n : ℤ)) x ⊤
        (show x ∈ (⊤ : Opens (ProjectiveSpectrum.top 𝒮)) from trivial)
        (AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection 𝒮 n a)) :
        degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 (n : ℤ)) x) :
      ProjectiveSpectrum.Proj.ModuleFiber (M := S) 𝒮 x) =
        LocalizedModule.mk (a : S) (1 : x.asHomogeneousIdeal.toIdeal.primeCompl) :=
  degreeZeroToGlobalSections_stalk 𝒮 (twistGrading (S := S) 𝒮 (n : ℤ)) x
    ⟨(a : S), mem_twistGrading_zero 𝒮 a⟩

end DCAG.AlgebraicGeometry.ProjTwistSections
