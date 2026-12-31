/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedDuality/ChartModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherent

/-!
# The small étale site of a scheme and of the algebraic space it represents

Let $U$ be an object of the big fppf site. The small étale site of the algebraic space $h_U$ is
equivalent to that of the scheme $U$ ([Stacks, Tag 04M0]).

## Main results

* `AlgebraicGeometry.Space.representedSmallEtaleEquivalence_inverse_isDenseSubsite`: the inverse of
  the equivalence is a dense subsite.
* `AlgebraicGeometry.Space.isIso_representedStructureMap`: the equivalence identifies the structure
  sheaves.

## References

* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- The inverse of the equivalence of the small étale sites of $h_U$ and of $U$ is a dense subsite.
-/
instance representedSmallEtaleEquivalence_inverse_isDenseSubsite :
    (representedSmallEtaleEquivalence B S hS U).inverse.IsDenseSubsite
      (representedSchemeSmallEtaleTopology B S hS U)
      (SmallEtale.topology B S hS (yoneda.obj U)) := by
  rw [← representedSmallEtaleEquivalence_topology B S hS U]
  exact inferInstanceAs ((representedSmallEtaleEquivalence B S hS U).symm.functor.IsDenseSubsite
    (representedSchemeSmallEtaleTopology B S hS U)
    ((representedSmallEtaleEquivalence B S hS U).symm.inverse.inducedTopology
      (representedSchemeSmallEtaleTopology B S hS U)))

/-- The morphism of the structure sheaves of $h_U$ and of $U$ is an isomorphism. -/
instance isIso_representedStructureMap : IsIso (representedStructureMap B S hS U) := by
  have h : (sheafToPresheaf _ RingCat.{u}).map (representedStructureMap B S hS U) = 𝟙 _ := rfl
  have : IsIso ((sheafToPresheaf _ RingCat.{u}).map (representedStructureMap B S hS U)) := by
    rw [h]; exact IsIso.id _
  exact isIso_of_fully_faithful (sheafToPresheaf _ RingCat.{u}) _

end AlgebraicGeometry.Space
