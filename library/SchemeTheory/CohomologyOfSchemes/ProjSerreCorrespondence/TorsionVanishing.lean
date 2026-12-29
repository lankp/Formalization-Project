/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjSerreCorrespondence/TorsionVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.DeRhamCohomology.ProjEulerSequence.StructureMorphism
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import SchemeTheory.ConstructionsOfSchemes.ProjSheafFunctoriality.Basic

/-!
# The associated sheaf of a torsion graded module on `Proj` vanishes

Let `S = ⨁_{n ≥ 0} 𝒜 n` be a nonnegatively graded ring, let `X = Proj 𝒜`, and let `M` be a
`ℤ`-graded `S`-module. This file proves that the associated sheaf `M̃` is a zero object when `M`
is torsion, in either of two forms: `M` is `𝒜₊`-power torsion, that is,
`IsIPowerTorsion S M (HomogeneousIdeal.irrelevant 𝒜).toIdeal` (every element of `M` is
annihilated by a positive power of the irrelevant ideal, More on Algebra, Definition 05E6), or the
homogeneous components of `M` vanish in all large degrees. No finiteness, degree-one generation or
Noetherian hypothesis is used.

## Main results

* `isZero_associatedModuleSheaf_of_isIPowerTorsion` and `isZero_associatedModuleSheafFunctor_obj`:
  the associated sheaf of an `𝒜₊`-power torsion graded module is a zero object, in the bare form
  and for the bundled functor `M ↦ M̃`.
* `exists_homogeneous_pos_degree_notMem`: a point of `Proj 𝒜` admits a homogeneous element of
  positive degree outside its prime.
* `isZero_associatedModuleSheaf_of_eventually_eq_zero`: the associated sheaf of a graded module
  whose homogeneous components vanish in all large degrees is a zero object.

## References

* [Stacks Project, Tag 0BXD](https://stacks.math.columbia.edu/tag/0BXD)
* [Stacks Project, Tag 05E6](https://stacks.math.columbia.edu/tag/05E6)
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

/-- Every point of `Proj 𝒜` has a homogeneous element of strictly positive degree outside its
homogeneous prime. -/
theorem exists_homogeneous_pos_degree_notMem (x : ProjectiveSpectrum.top 𝒜) :
    ∃ (k : ℕ) (_ : 0 < k) (g : S), g ∈ 𝒜 k ∧ g ∉ x.asHomogeneousIdeal := by
  by_contra! h
  exact x.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le 𝒜).mpr fun k hk g hg => h k hk g hg)

end DCAG.AlgebraicGeometry.ProjSerreCorrespondence

end
