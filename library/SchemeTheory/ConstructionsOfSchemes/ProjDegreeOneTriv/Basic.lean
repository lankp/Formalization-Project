/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjDegreeOneTriv/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.LimitsOfSchemes.FiniteAffineCover
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Absolute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualSurjective
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistEpi.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.GoodOpenClose.Basic
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Pullback
public import Preliminaries.Categories.Functor.Bifunctor
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.CategoryTheory.Idempotents.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.TwistPowers
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A degree-one element generates `𝒪(1)` on its standard open

Let `𝒮` be a graded ring and `f` homogeneous of degree one. The trivializing section of `𝒪(1)` over
`D₊(f)` [Stacks, Tag 01MS] is the restriction of the global section `degreeSection 𝒮 1 f` [Stacks,
Tag 01MP].

## Main definitions

* `degreeOneSection`: the restriction of the global section `degreeSection 𝒮 1 f` of `𝒪(1)` to an
  open contained in `D₊(f)`, with the index of the twist written as `1 * 1`, as in
  `trivializingSection`.

## Main results

* `degreeOneSection_eq_trivializingSection`: for `f` homogeneous of degree one, the trivializing
  section of `𝒪(1)` over `D₊(f)` is the restriction of the global section defined by `f`.
* `bijective_smul_degreeOneSection`: on every open contained in `D₊(f)`, multiplication by the
  restriction of `degreeSection 𝒮 1 f` is a bijection from the sections of the structure sheaf to
  those of `𝒪(1)`.
* `exists_mem_basicOpen_degreeOne`: if the graded ring is generated in degree one over its
  degree-zero part, every point of `Proj` lies in `D₊(g)` for some homogeneous `g` of degree one.

## References

* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTrivialization
open DCAG.AlgebraicGeometry.ProjTwistSections

namespace DCAG.AlgebraicGeometry.ProjDegreeOneTriv

universe u w

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {f : S}

/-- The value of the trivializing section of `𝒪(1)` on `D₊(f)` is the fraction `f / 1`. -/
theorem trivializingFun_one {W : Opens (ProjectiveSpectrum.top 𝒮)}
    (hW : W ≤ ProjectiveSpectrum.basicOpen 𝒮 f) (x : W) :
    trivializingFun 𝒮 (1 : ℤ) hW x =
      LocalizedModule.mk f (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl) :=
  LocalizedModule.mk_eq.mpr ⟨1, by simp⟩

/-- The restriction of the global section `degreeSection 𝒮 1 f` of `𝒪(1)` to an open contained in
`D₊(f)`, with the index of the twist written as `1 * 1`, as in `trivializingSection`. -/
noncomputable def degreeOneSection (hf : f ∈ 𝒮 1) {W : Opens (ProjectiveSpectrum.top 𝒮)}
    (_hW : W ≤ ProjectiveSpectrum.basicOpen 𝒮 f) :
    moduleSections 𝒮 (twistGrading (S := S) 𝒮 ((1 : ℤ) * ((1 : ℕ) : ℤ))) W :=
  (twistingSheaf 𝒮 (1 : ℤ)).val.map (homOfLE (le_top : W ≤ ⊤)).op
    (degreeSection 𝒮 1 ⟨f, hf⟩)

/-- For `f` homogeneous of degree one, the trivializing section of `𝒪(1)` over `D₊(f)` is the
restriction of the global section defined by `f`. -/
theorem degreeOneSection_eq_trivializingSection (hf : f ∈ 𝒮 1)
    {W : Opens (ProjectiveSpectrum.top 𝒮)}
    (hW : W ≤ ProjectiveSpectrum.basicOpen 𝒮 f) :
    degreeOneSection 𝒮 hf hW = trivializingSection 𝒮 hf (1 : ℤ) hW :=
  Subtype.ext (funext fun x ↦
    (degreeSection_apply 𝒮 1 ⟨f, hf⟩ _).trans (trivializingFun_one 𝒮 hW x).symm)

/-- On every open contained in `D₊(f)`, multiplication by the restriction of `degreeSection 𝒮 1 f`
is a bijection from the sections of the structure sheaf to those of `𝒪(1)`. -/
theorem bijective_smul_degreeOneSection (hf : f ∈ 𝒮 1)
    {W : Opens (ProjectiveSpectrum.top 𝒮)}
    (hW : W ≤ ProjectiveSpectrum.basicOpen 𝒮 f) :
    Function.Bijective (fun r : (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj.obj (op W) ↦
      r • degreeOneSection 𝒮 hf hW) :=
  degreeOneSection_eq_trivializingSection 𝒮 hf hW ▸
    bijective_trivializingHom 𝒮 hf (1 : ℤ) hW

/-- If the graded ring is generated in degree one over its degree-zero part, every point of `Proj`
lies in `D₊(g)` for some homogeneous `g` of degree one. -/
@[ega "II 3.1.6" "special case"]
theorem exists_mem_basicOpen_degreeOne
    (hgen : Algebra.adjoin (𝒮 0) (𝒮 1 : Set S) = ⊤) (x : ProjectiveSpectrum.top 𝒮) :
    ∃ g : 𝒮 1, x ∈ ProjectiveSpectrum.basicOpen 𝒮 (g : S) := by
  have hx : x ∈ (⨆ g : 𝒮 1, AlgebraicGeometry.Proj.basicOpen 𝒮 (g : S)) := by
    rw [DCAG.AlgebraicGeometry.ProjRepresentsF1.iSup_basicOpen_degreeOne_eq_top 𝒮 hgen]
    exact trivial
  obtain ⟨g, hg⟩ := Opens.mem_iSup.mp hx
  exact ⟨g, hg⟩

end DCAG.AlgebraicGeometry.ProjDegreeOneTriv

end
