/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CodimOneSubscheme/ProjHeightOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.Topology
public import SchemeTheory.Divisors.ProjRegrading
public import SchemeTheory.Divisors.ProjChartKernel.Localization
public import SchemeTheory.Divisors.NoEmbeddedPoints
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.Dimension.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Morphism
public import SchemeTheory.ConstructionsOfSchemes.ProjBaseChange.IsIso
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.ConstructionsOfSchemes.Blowup.ProjBaseChangeGlobal
public import SchemeTheory.CohomologyOfSchemes.ProjNoetherian.Basic
public import Preliminaries.Topology.Dimension.NowhereDense
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraGrading
public import Preliminaries.CommutativeAlgebra.SymmetricPower.FreePresentation
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.Proj.LaurentAway
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.LinearEquiv
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.CohomologyOfSchemes.ProjSaturation.Basic

/-!
# Elements of degree one outside an ideal of a graded ring

Let `S = ⨁_{n ≥ 0} 𝒮 n` be a graded ring generated in degree one over `𝒮 0`. An ideal that does not
contain the irrelevant ideal does not contain all elements of degree one.

## Main results

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.exists_mem_degreeOne_notMem`: an ideal that does not
  contain the irrelevant ideal omits a degree-one element, when the graded ring is generated in
  degree one over its degree-zero part
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace HomogeneousLocalization
universe u

/-! ### Codimension one from the dimension of a subset -/

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

open AlgebraicGeometry

/-! ### A prime omitting the irrelevant ideal omits a degree-one element -/

section DegreeOne

variable {S : Type*} {σ : Type*} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- An ideal that does not contain the irrelevant ideal omits a degree-one element, when the graded
ring is generated in degree one over its degree-zero part. -/
@[ega "II 2.1.3" "special case"]
theorem exists_mem_degreeOne_notMem (hgen : Algebra.adjoin (𝒮 0) ((𝒮 1 : Set S)) = ⊤)
    {p : Ideal S} (hirr : ¬(HomogeneousIdeal.irrelevant 𝒮).toIdeal ≤ p) :
    ∃ f ∈ 𝒮 1, f ∉ p := by
  by_contra hc
  push Not at hc
  exact hirr (span_degreeOne_eq_irrelevant 𝒮 hgen ▸ Ideal.span_le.mpr hc)

end DegreeOne

end AlgebraicGeometry.ProjectiveSpectrum.Proj

end
