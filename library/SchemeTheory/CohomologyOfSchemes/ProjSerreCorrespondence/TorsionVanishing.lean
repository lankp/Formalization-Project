/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjSerreCorrespondence/TorsionVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.MoreOnAlgebra.Derivation.Extension
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjSheafFunctoriality.Basic
public import SchemeTheory.DeRhamCohomology.ProjEulerSequence.StructureMorphism
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative

/-!
# Points of the projective spectrum

## Main results

* `exists_homogeneous_pos_degree_notMem`: outside the homogeneous prime of a point there is a
  homogeneous element of positive degree.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0BXD
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj
open scoped DCAG.GradedLocalization

namespace DCAG.AlgebraicGeometry.ProjSerreCorrespondence

universe u v w t

variable {S : Type u} {M : Type v} {σ : Type w} {τ : Type t}
  [CommRing S] [AddCommGroup M] [Module S M]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [SetLike.GradedSMul 𝒜 𝒨]

/-- Outside the homogeneous prime of a point of `Proj` there is a homogeneous element of positive
degree. -/
theorem exists_homogeneous_pos_degree_notMem (x : ProjectiveSpectrum.top 𝒜) :
    ∃ (k : ℕ) (_ : 0 < k) (g : S), g ∈ 𝒜 k ∧ g ∉ x.asHomogeneousIdeal := by
  by_contra h
  push Not at h
  exact x.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le 𝒜).mpr fun k hk g hg ↦ h k hk g hg)

end DCAG.AlgebraicGeometry.ProjSerreCorrespondence
