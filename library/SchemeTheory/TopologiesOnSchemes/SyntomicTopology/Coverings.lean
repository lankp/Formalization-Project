/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/SyntomicTopology/Coverings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.SmoothMorphisms.Basic
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings

/-!
# Smooth and Zariski coverings are syntomic

## Main results

* `AlgebraicGeometry.isSyntomicCovering_of_mem_smoothPrecoverage`: smooth coverings.
* `AlgebraicGeometry.isSyntomicCovering_of_mem_zariskiPrecoverage`: Zariski coverings.

## References

* [Stacks Project, Tag 0226](https://stacks.math.columbia.edu/tag/0226)
-/

@[expose] public section

open CategoryTheory MorphismProperty

universe u v

namespace AlgebraicGeometry

/-- Every smooth covering is a syntomic covering. -/
@[stacks 0226 "smooth coverings"]
theorem isSyntomicCovering_of_mem_smoothPrecoverage
    {T : Scheme.{u}} {I : Type v} {X : I → Scheme.{u}} {f : ∀ i, X i ⟶ T}
    (hf : Presieve.ofArrows X f ∈ Scheme.precoverage (@Smooth.{u}) T) :
    IsSyntomicCovering X f := by
  obtain ⟨hc, hs⟩ := (Scheme.ofArrows_mem_precoverage_iff (P := @Smooth.{u})).mp hf
  exact ⟨fun i ↦ @syntomic_of_smooth _ _ (f i) (hs i),
    by simpa only [Set.eq_univ_iff_forall, Set.mem_iUnion] using hc⟩

/-- Every Zariski covering is a syntomic covering. -/
@[stacks 0226 "Zariski coverings"]
theorem isSyntomicCovering_of_mem_zariskiPrecoverage
    {T : Scheme.{u}} {I : Type v} {X : I → Scheme.{u}} {f : ∀ i, X i ⟶ T}
    (hf : Presieve.ofArrows X f ∈ Scheme.zariskiPrecoverage T) :
    IsSyntomicCovering X f :=
  isSyntomicCovering_of_mem_smoothPrecoverage
    (Scheme.precoverage_mono (P := @IsOpenImmersion.{u}) (Q := @Smooth.{u})
      (fun _ _ _ hg ↦ let := hg; inferInstance) T hf)

end AlgebraicGeometry
