/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Representable/Bootstrap/SheafFromSubsheaves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductDecomposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# Covering sieves of the big fppf site over a scheme

Every covering sieve contains the members of a covering.

## Main results

* `AlgebraicGeometry.Space.exists_overCovering_refining_sieve`: a covering sieve contains the
  members of a covering.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-- Every covering sieve of the big fppf site over `S` contains the members of a covering. -/
theorem exists_overCovering_refining_sieve
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U : BigFppfOver B S hS} {R : Sieve U} (hR : R ∈ BigFppfOver.topology B S hS U) :
    ∃ E : PreZeroHypercover.{u + 1} U,
      BigFppfOver.IsCovering B S hS ⟨U, E⟩ ∧ E.presieve₀ ≤ R := by
  rw [BigFppfOver.topology, GrothendieckTopology.mem_over_iff] at hR
  obtain ⟨E, hE, hle⟩ := exists_covering_refining_sieve B hR
  refine ⟨⟨E.I₀, fun i ↦ Over.mk (E.f i ≫ U.hom), fun i ↦ Over.homMk (E.f i) rfl⟩, hE, ?_⟩
  exact Presieve.ofArrows_le_iff.2 fun i ↦ (Sieve.overEquiv_iff R (E.f i)).mp (hle _ _ ⟨i⟩)

end AlgebraicGeometry.Space

end
