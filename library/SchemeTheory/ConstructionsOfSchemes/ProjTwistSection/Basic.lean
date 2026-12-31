/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistSection/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistSectionRing
public import SchemeTheory.ConstructionsOfSchemes.ProjTrivialization.Basic
public import SchemeTheory.Divisors.NormAmple.Nonvanishing

/-!
# The section of `𝒪(1)` defined by an element of degree one

Let `𝒮` be a nonnegatively graded ring. An element `f ∈ 𝒮 d` defines the global section `f / 1` of
`𝒪_{Proj 𝒮}(d)`. For `d = 1` this section is a basis of `𝒪(1)` on `D₊(f)`, so that `D₊(f)` lies in
its nonvanishing locus.

## Main definitions

* `twistingModule`: the twisting sheaf `𝒪_{Proj 𝒮}(d)`, as a module on the scheme `Proj 𝒮`.
* `homogeneousSection`: the global section `f / 1` of `𝒪_{Proj 𝒮}(d)` determined by a homogeneous
  element `f` of degree `d`.
* `degreeOneGenerator`: the section `f / 1` is a basis of `𝒪(1)` on `D₊(f)`: multiplication by it is
  bijective on every open contained in `D₊(f)`.

## Main results

* `homogeneousSection_eval_eq_trivializingSection`: on an open contained in `D₊(f)` the section
  `f / 1` of `𝒪(1)` is the section that trivializes `𝒪(1)` there ([Stacks, Tag 01MS]).
* `basicOpen_le_nonvanishingOpen_homogeneousSection`: the section `f / 1` of `𝒪(1)` does not vanish
  at any point of `D₊(f)`.

## References

* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u

namespace DCAG.ProjTwistSection

variable {S : Type u} {σ : Type u} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
    (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- The twisting sheaf `𝒪_{Proj 𝒮}(d)`, as a module on the scheme `Proj 𝒮`. -/
noncomputable abbrev twistingModule (d : ℤ) : (AlgebraicGeometry.Proj 𝒮).Modules :=
  twistingSheaf 𝒮 d

/-- The global section `f / 1` of `𝒪_{Proj 𝒮}(d)` determined by a homogeneous element `f` of degree
`d`. -/
noncomputable def homogeneousSection {d : ℕ} (f : S) (hf : f ∈ 𝒮 d) :
    (twistingModule 𝒮 (d : ℤ)).sections :=
  DCAG.SheafOfModules.sectionsOfTop (X := (AlgebraicGeometry.Proj 𝒮).toRingedSpace)
    (twistingModule 𝒮 (d : ℤ)) (degreeSection 𝒮 d ⟨f, hf⟩)

/-- On an open contained in `D₊(f)` the section `f / 1` of `𝒪(1)` is the section
`DCAG.AlgebraicGeometry.ProjTrivialization.trivializingSection` that trivializes `𝒪(1)` there. -/
theorem homogeneousSection_eval_eq_trivializingSection (f : S) (hf : f ∈ 𝒮 1)
    {V : Opens (ProjectiveSpectrum.top 𝒮)} (hV : V ≤ ProjectiveSpectrum.basicOpen 𝒮 f) :
    (((homogeneousSection 𝒮 f hf).eval (op V) : _) :
        ↥(moduleSections 𝒮 (twistGrading 𝒮 (1 * ((1 : ℕ) : ℤ))) V))
      = DCAG.AlgebraicGeometry.ProjTrivialization.trivializingSection 𝒮 hf 1 hV := by
  apply Subtype.ext
  funext x
  have := x.1.isPrime
  rw [DCAG.AlgebraicGeometry.ProjTrivialization.trivializingSection]
  change LocalizedModule.mk f (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl)
      = DCAG.AlgebraicGeometry.ProjTrivialization.trivializingFun 𝒮 1 hV x
  rw [DCAG.AlgebraicGeometry.ProjTrivialization.trivializingFun]
  change Localization.mk f (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl) = _
  exact congrArg₂ Localization.mk (pow_one f).symm (Subtype.ext (pow_zero f).symm)

/-- The section `f / 1` is a basis of `𝒪(1)` on `D₊(f)`: multiplication by it is bijective on every
open contained in `D₊(f)`. -/
noncomputable def degreeOneGenerator (f : S) (hf : f ∈ 𝒮 1) :
    DCAG.SheafOfModules.GeneratorSections (AlgebraicGeometry.Proj 𝒮).toRingedSpace
      (twistingModule 𝒮 1) (ProjectiveSpectrum.basicOpen 𝒮 f) :=
  ⟨(homogeneousSection 𝒮 f hf).eval (op (ProjectiveSpectrum.basicOpen 𝒮 f)), by
    intro V hVle
    have hres : (homogeneousSection 𝒮 f hf).eval (op V) =
        (twistingModule 𝒮 1).val.restrictₛₗ (homOfLE hVle).op
          ((homogeneousSection 𝒮 f hf).eval (op (ProjectiveSpectrum.basicOpen 𝒮 f))) :=
      (PresheafOfModules.sections_property (homogeneousSection 𝒮 f hf) (homOfLE hVle).op).symm
    rw [← hres, homogeneousSection_eval_eq_trivializingSection 𝒮 f hf hVle]
    exact DCAG.AlgebraicGeometry.ProjTrivialization.bijective_trivializingHom 𝒮 hf 1 hVle⟩

/-- The section `f / 1` of `𝒪(1)` does not vanish at any point of `D₊(f)`. -/
theorem basicOpen_le_nonvanishingOpen_homogeneousSection (f : S) (hf : f ∈ 𝒮 1)
    [DCAG.SheafOfModules.IsInvertible (AlgebraicGeometry.Proj 𝒮).presheaf
      (structureSheafRing
        (AlgebraicGeometry.Proj 𝒮).toRingedSpace).property (twistingModule 𝒮 1)] :
    ProjectiveSpectrum.basicOpen 𝒮 f ≤
      DCAG.SheafOfModules.nonvanishingOpen (X := (AlgebraicGeometry.Proj 𝒮).toRingedSpace)
        (twistingModule 𝒮 1) (homogeneousSection 𝒮 f hf) := by
  intro x hx
  exact (DCAG.SheafOfModules.mem_nonvanishingLocus_iff_isUnit_ringGerm (twistingModule 𝒮 1)
    (homogeneousSection 𝒮 f hf) (degreeOneGenerator 𝒮 f hf) 1 ((one_smul _ _).symm) x hx).mpr
    (by simp)

end DCAG.ProjTwistSection

end
