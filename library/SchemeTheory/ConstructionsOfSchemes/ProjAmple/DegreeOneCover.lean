/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjAmple/DegreeOneCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistFlatness.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistEpi.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.CommonDegreeTwist.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjTwistQuotient.Basic
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import Preliminaries.SheavesOfModules.ProjTwistFunctor.Basic
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistDegreeOneCover.Basic

/-!
# Ampleness of `𝒪(1)` on a `Proj` covered by opens of elements of degree one

Let `𝒮` be a nonnegatively graded ring such that `Proj 𝒮` is quasi-compact and covered by the opens
`D₊(g)` with `g` of degree one. Then `𝒪(1)` is invertible and ample.

## Main results

* `isAmple_twistingModule_one`: if `Proj 𝒮` is quasi-compact and every point lies in `D₊(g)` for
  some `g` of degree one, then `𝒪(1)` is ample.

## References

* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
-/

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
  (isInvertible_twistingSheaf_of_ratioLocus_eq_top twistMultiplicationMap)
open DCAG.AlgebraicGeometry.TwistTensor (isIso_twistMultiplicationMap_of_ratioLocus_eq_top)

universe u

namespace DCAG.ProjDegreeOneCover

variable {S σ : Type u} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- If every point of `Proj 𝒮` lies in `D₊(g)` for some `g` of degree one, these opens cover `Proj
𝒮`. -/
theorem degreeOneCover_of_forall_exists
    (hcov : ∀ x : ProjectiveSpectrum.top 𝒮, ∃ g ∈ 𝒮 1, x ∈ ProjectiveSpectrum.basicOpen 𝒮 g) :
    DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.DegreeOneCover 𝒮 := by
  refine top_le_iff.mp fun x _ ↦ ?_
  obtain ⟨g, hg, hxg⟩ := hcov x
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨g, hg⟩, hxg⟩

/-- If `Proj 𝒮` is quasi-compact and every point lies in `D₊(g)` for some `g` of degree one, then
`𝒪(1)` is ample. -/
theorem isAmple_twistingModule_one (hcpt : CompactSpace (AlgebraicGeometry.Proj 𝒮))
    (hcov : ∀ x : ProjectiveSpectrum.top 𝒮, ∃ g ∈ 𝒮 1, x ∈ ProjectiveSpectrum.basicOpen 𝒮 g) :
    @AlgebraicGeometry.Scheme.Modules.IsAmple (AlgebraicGeometry.Proj 𝒮)
      (DCAG.ProjTwistSection.twistingModule 𝒮 1)
      (DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertible_twistingSheaf 𝒮
        (degreeOneCover_of_forall_exists 𝒮 hcov) 1) :=
  @DCAG.ProjAmple.isAmple_twistingModule_one _ _ _ _ _ 𝒮 _
    (DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertible_twistingSheaf 𝒮
      (degreeOneCover_of_forall_exists 𝒮 hcov) 1) hcpt hcov

end DCAG.ProjDegreeOneCover

end
