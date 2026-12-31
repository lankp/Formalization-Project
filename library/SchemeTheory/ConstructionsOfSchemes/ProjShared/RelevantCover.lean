/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjShared/RelevantCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjBasicOpen

/-!
# The relevant basic opens of `Proj 𝒜`

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring. The standard opens `D₊(f)`, for `f` homogeneous of
positive degree, cover `Proj 𝒜` and form a basis of its topology.

## Main results

* `DCAG.AlgebraicGeometry.ProjShared.exists_homogeneous_pos_notMem`: A point of `Proj 𝒜` omits some
  homogeneous element of positive degree.
* `DCAG.AlgebraicGeometry.ProjShared.exists_basicOpen_homogeneous_le`: Between a point of `Proj 𝒜`
  and an open containing it there is a standard open `D₊(f)` of a homogeneous `f` of positive
  degree.

## References

* [Stacks Project, Tag 01M5](https://stacks.math.columbia.edu/tag/01M5)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
-/

@[expose] public section

open AlgebraicGeometry HomogeneousIdeal TopologicalSpace

namespace DCAG.AlgebraicGeometry.ProjShared

universe u w

variable {A : Type u} {σ : Type w} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- A point of `Proj 𝒜` omits some homogeneous element of positive degree. -/
theorem exists_homogeneous_pos_notMem (x : Proj 𝒜) :
    ∃ (n : ℕ) (f : A), 0 < n ∧ f ∈ 𝒜 n ∧ f ∉ x.asHomogeneousIdeal := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  exact x.not_irrelevant_le <| (HomogeneousIdeal.irrelevant_le 𝒜).mpr
    fun i hi f hf ↦ hcon i f hi hf

/-- Between a point of `Proj 𝒜` and an open containing it there is a standard open `D₊(f)` of a
homogeneous `f` of positive degree. -/
theorem exists_basicOpen_homogeneous_le {U : (Proj 𝒜).Opens} {x : Proj 𝒜} (hx : x ∈ U) :
    ∃ (n : ℕ) (f : A), 0 < n ∧ f ∈ 𝒜 n ∧ x ∈ Proj.basicOpen 𝒜 f ∧
      Proj.basicOpen 𝒜 f ≤ U :=
  ProjectiveSpectrum.exists_homogeneous_basicOpen_le 𝒜 hx

end DCAG.AlgebraicGeometry.ProjShared
