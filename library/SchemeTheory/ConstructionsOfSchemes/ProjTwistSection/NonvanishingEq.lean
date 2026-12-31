/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistSection/NonvanishingEq.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjTwistSection.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The nonvanishing locus of the section of `𝒪(1)` defined by an element of degree one

Let `𝒮` be a nonnegatively graded ring such that the opens `D₊(g)` with `g ∈ 𝒮 1` cover `Proj 𝒮`.
For `f ∈ 𝒮 1` the global section `f / 1` of `𝒪(1)` does not vanish exactly on `D₊(f)`.

## Main results

* `mem_basicOpen_of_mem_nonvanishingOpen_homogeneousSection`: a point of `D₊(g)`, for `g ∈ 𝒮 1`, at
  which the section `f / 1` of `𝒪(1)` does not vanish lies in `D₊(f)`.
* `nonvanishingOpen_homogeneousSection_le_basicOpen`: if the opens `D₊(g)` with `g ∈ 𝒮 1` cover
  `Proj 𝒮`, the nonvanishing locus of the section `f / 1` of `𝒪(1)` lies in `D₊(f)`.
* `nonvanishingOpen_homogeneousSection_eq_basicOpen`: if the opens `D₊(g)` with `g ∈ 𝒮 1` cover
  `Proj 𝒮`, the nonvanishing locus of the section `f / 1` of `𝒪(1)` is `D₊(f)`.

## References

* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
* [Stacks Project, Tag 01MT](https://stacks.math.columbia.edu/tag/01MT)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTrivialization

universe u

namespace DCAG.ProjTwistSection

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Type u} {σ : Type u} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
    (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- The ideal underlying a point of `ProjectiveSpectrum 𝒮` is prime. -/
local instance (x : ProjectiveSpectrum.top 𝒮) : x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

variable [DCAG.SheafOfModules.IsInvertible (AlgebraicGeometry.Proj 𝒮).presheaf
    (structureSheafRing (AlgebraicGeometry.Proj
      𝒮).toRingedSpace).property
    (twistingModule 𝒮 1)]

/-- A point of `D₊(g)`, for `g ∈ 𝒮 1`, at which the section `f / 1` of `𝒪(1)` does not vanish lies
in `D₊(f)`. -/
@[ega "II 3.3.3" "(f)"]
theorem mem_basicOpen_of_mem_nonvanishingOpen_homogeneousSection
    (f : S) (hf : f ∈ 𝒮 1) {g : S} (hg : g ∈ 𝒮 1)
    (x : ProjectiveSpectrum.top 𝒮) (hxg : x ∈ ProjectiveSpectrum.basicOpen 𝒮 g)
    (hx : x ∈ DCAG.SheafOfModules.nonvanishingOpen
      (X := (AlgebraicGeometry.Proj 𝒮).toRingedSpace) (twistingModule 𝒮 1)
      (homogeneousSection 𝒮 f hf)) :
    x ∈ ProjectiveSpectrum.basicOpen 𝒮 f := by
  set L := twistingModule 𝒮 1 with hL
  set s := homogeneousSection 𝒮 f hf with hs
  set V := DCAG.SheafOfModules.nonvanishingOpen
      (X := (AlgebraicGeometry.Proj 𝒮).toRingedSpace) L s ⊓ ProjectiveSpectrum.basicOpen 𝒮 g
    with hV
  have hxV : x ∈ V := ⟨hx, hxg⟩
  have hVg : V ≤ ProjectiveSpectrum.basicOpen 𝒮 g := inf_le_right
  obtain ⟨r, hr⟩ := (DCAG.SheafOfModules.bijective_smul_of_subset_nonvanishingLocus
    L s V (fun y hy ↦ hy.1)).2 (trivializingSection 𝒮 hg 1 hVg)
  have key := congrArg Subtype.val hr
  have key2 : HomogeneousLocalization.val (r.1 ⟨x, hxV⟩) *
      Localization.mk f (1 : x.asHomogeneousIdeal.toIdeal.primeCompl)
      = trivializingFun 𝒮 1 hVg ⟨x, hxV⟩ := congrFun key ⟨x, hxV⟩
  have hunit : IsUnit (trivializingFun 𝒮 1 hVg ⟨x, hxV⟩) := isUnit_trivializingFun 𝒮 1 hVg _
  rw [← key2] at hunit
  have hf1 : IsUnit (Localization.mk f (1 : x.asHomogeneousIdeal.toIdeal.primeCompl)) :=
    isUnit_of_mul_isUnit_right hunit
  rw [Localization.mk_eq_mk'] at hf1
  exact (IsLocalization.AtPrime.isUnit_mk'_iff _ x.asHomogeneousIdeal.toIdeal f 1).mp hf1

/-- If the opens `D₊(g)` with `g ∈ 𝒮 1` cover `Proj 𝒮`, the nonvanishing locus of the section `f /
1` of `𝒪(1)` lies in `D₊(f)`. -/
@[ega "II 3.3.3" "(f)"]
theorem nonvanishingOpen_homogeneousSection_le_basicOpen (f : S) (hf : f ∈ 𝒮 1)
    (hcov : ∀ x : ProjectiveSpectrum.top 𝒮,
      ∃ g : S, g ∈ 𝒮 1 ∧ x ∈ ProjectiveSpectrum.basicOpen 𝒮 g) :
    DCAG.SheafOfModules.nonvanishingOpen (X := (AlgebraicGeometry.Proj 𝒮).toRingedSpace)
        (twistingModule 𝒮 1) (homogeneousSection 𝒮 f hf)
      ≤ ProjectiveSpectrum.basicOpen 𝒮 f := by
  intro x hx
  obtain ⟨g, hg, hxg⟩ := hcov x
  exact mem_basicOpen_of_mem_nonvanishingOpen_homogeneousSection 𝒮 f hf hg x hxg hx

/-- If the opens `D₊(g)` with `g ∈ 𝒮 1` cover `Proj 𝒮`, the nonvanishing locus of the section `f /
1` of `𝒪(1)` is `D₊(f)`. -/
@[ega "II 2.6.3" "Degree d = 1", ega "II 3.3.3" "special case"]
theorem nonvanishingOpen_homogeneousSection_eq_basicOpen (f : S) (hf : f ∈ 𝒮 1)
    (hcov : ∀ x : ProjectiveSpectrum.top 𝒮,
      ∃ g : S, g ∈ 𝒮 1 ∧ x ∈ ProjectiveSpectrum.basicOpen 𝒮 g) :
    DCAG.SheafOfModules.nonvanishingOpen (X := (AlgebraicGeometry.Proj 𝒮).toRingedSpace)
        (twistingModule 𝒮 1) (homogeneousSection 𝒮 f hf)
      = ProjectiveSpectrum.basicOpen 𝒮 f :=
  le_antisymm (nonvanishingOpen_homogeneousSection_le_basicOpen 𝒮 f hf hcov)
    (basicOpen_le_nonvanishingOpen_homogeneousSection 𝒮 f hf)

end DCAG.ProjTwistSection

end
