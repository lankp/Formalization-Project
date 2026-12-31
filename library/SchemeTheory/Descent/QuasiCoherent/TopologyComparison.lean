/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/TopologyComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings

/-!
# Syntomic coverings and the syntomic precoverage

A family of morphisms of schemes is a syntomic covering if and only if it belongs to the precoverage
of syntomic morphisms.

## References

* [Stacks Project, Tag 0225](https://stacks.math.columbia.edu/tag/0225)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe v₂ v₁ u₂ u₁ u v

namespace AlgebraicGeometry

/-- A family of morphisms of schemes is a syntomic covering if and only if its presieve belongs
to the precoverage of syntomic morphisms. -/
theorem isSyntomicCovering_iff_mem_precoverage {T : Scheme.{u}} {I : Type v}
    {X : I → Scheme.{u}} {f : ∀ i, X i ⟶ T} :
    IsSyntomicCovering X f ↔
      Presieve.ofArrows X f ∈ Scheme.precoverage (@Syntomic : MorphismProperty Scheme.{u}) T := by
  refine Iff.trans ?_
    (Scheme.ofArrows_mem_precoverage_iff (P := (@Syntomic : MorphismProperty Scheme.{u}))).symm
  constructor
  · exact fun hf ↦ ⟨fun x ↦ by simpa using Set.eq_univ_iff_forall.mp hf.2 x, hf.1⟩
  · exact fun hf ↦ ⟨hf.2, Set.eq_univ_iff_forall.mpr fun x ↦ by simpa using hf.1 x⟩

end AlgebraicGeometry

end
