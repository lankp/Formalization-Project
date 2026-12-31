/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistChartLocality/ComparisonSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Comparison
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.SectionsAlgebra

/-!
# The comparison map of twists on sections over a standard open

Over the standard open `D₊(f)` the morphism `DCAG.ProjTwistComparison.pushforwardTwistMap` sends the
section `m / f ^ k` to `ψ m / (ψ f) ^ k`.

## Main results

* `DCAG.AlgebraicGeometry.TwistChartLocality.fibreMap_moduleToFiber_comparison`: The map of fibres
  sends the image of an element of `A[1/f]` to the image of its value under `awayModuleMap`.
* `DCAG.AlgebraicGeometry.TwistChartLocality.sectionsMap_degreeZeroToSection_val`: The chart formula
  for the comparison map the twist transport is about.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousIdeal HomogeneousLocalization TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace DCAG.AlgebraicGeometry.TwistChartLocality

universe u

variable {A B : Type u} {σ τ : Type u}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-- The map of fibres sends the image of an element of `A[1/f]` to the image of its value under
`awayModuleMap`. -/
theorem fibreMap_moduleToFiber_comparison (ψ : 𝒜 →+*ᵍ ℬ) (hψ : ℬ₊ ≤ 𝒜₊.map ψ) {f : A}
    (y : ↥((ProjectiveSpectrum.basicOpen 𝒜 f).comap (ProjectiveSpectrum.comap ψ hψ)))
    (hy : y.1 ∈ ProjectiveSpectrum.basicOpen ℬ (ψ f))
    (w : LocalizedModule.Away (R := A) f A) :
    DCAG.ProjTwistComparison.fibreMap ψ hψ y.1
        (moduleToFiber (M := A) 𝒜 f ⟨ProjectiveSpectrum.comapFun ψ hψ y.1, y.2⟩ w) =
      moduleToFiber (M := B) ℬ (ψ f) ⟨y.1, hy⟩ (awayModuleMap 𝒜 ℬ ψ f w) := by
  induction w using LocalizedModule.induction_on with
  | h m s =>
    obtain ⟨k, hk⟩ := s.2
    have hs : ψ (s : A) ∈ Submonoid.powers (ψ f) := ⟨k, by rw [← hk, map_pow]⟩
    rw [moduleToFiber_mk, DCAG.ProjTwistComparison.fibreMap_mk,
      awayModuleMap_mk 𝒜 ℬ ψ f m s hs, moduleToFiber_mk]

/-- The chart formula for the comparison map the twist transport is about. -/
theorem sectionsMap_degreeZeroToSection_val (ψ : 𝒜 →+*ᵍ ℬ) (hψ : ℬ₊ ≤ 𝒜₊.map ψ) (n : ℤ)
    {f : A} (v : GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 n) f)
    (y : ↥((ProjectiveSpectrum.basicOpen 𝒜 f).comap (ProjectiveSpectrum.comap ψ hψ)))
    (hy : y.1 ∈ ProjectiveSpectrum.basicOpen ℬ (ψ f)) :
    (DCAG.ProjTwistComparison.sectionsMap ψ hψ n (ProjectiveSpectrum.basicOpen 𝒜 f)
        (degreeZeroToSection 𝒜 (twistGrading (S := A) 𝒜 n) f v)).1 y =
      (degreeZeroToSection ℬ (twistGrading (S := B) ℬ n) (ψ f)
        (twistDegreeZeroMap 𝒜 ℬ ψ f n v)).1 ⟨y.1, hy⟩ :=
  fibreMap_moduleToFiber_comparison 𝒜 ℬ ψ hψ y hy v.1

end DCAG.AlgebraicGeometry.TwistChartLocality
