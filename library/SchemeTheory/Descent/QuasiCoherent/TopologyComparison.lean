/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/TopologyComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Over
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Properties
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
public import Preliminaries.Tags.StacksAttribute

/-!
# Syntomic coverings are fpqc, and the sheaf condition passes to a coarser topology

Tag 03DT asserts the sheaf condition for the presheaf of Tag 03DS with respect to Zariski,
étale, smooth, syntomic, fppf and fpqc coverings.  The Stacks proof treats only the fpqc case and
obtains the other five from the comparison of coverings, since each of the five other covering
notions is fpqc.  This file supplies the two ingredients of that reduction which were missing:
the syntomic comparison, and the transfer of the sheaf condition along an inclusion of
Grothendieck topologies localized at an object.

## Main results

* `AlgebraicGeometry.isSyntomicCovering_iff_mem_precoverage` identifies the predicate of Tag 0225
  with membership of the presieve in the precoverage of syntomic morphisms, and
  `AlgebraicGeometry.isSyntomicCovering_mem_fppfPrecoverage` together with
  `AlgebraicGeometry.isSyntomicCovering_mem_fpqcPrecoverage` restate the two comparisons for a
  family satisfying that predicate.

## Implementation notes

The syntomic comparison is stated both as an inclusion of precoverages and, for a family
satisfying `AlgebraicGeometry.IsSyntomicCovering`, as membership of the generated presieve.  The
two are not interchangeable without `AlgebraicGeometry.Scheme.ofArrows_mem_precoverage_iff`: the
predicate of Tag 0225 records joint surjectivity as an equality of the union of the ranges with
the whole space, while a precoverage records it as a pointwise existential.

`DCAG.Sites.isSheaf_over_of_le` is `CategoryTheory.Presheaf.IsSheaf.of_le` together with the
observation that `CategoryTheory.GrothendieckTopology.over` is monotone: a sieve of
`CategoryTheory.Over X` is covering for `J.over X` exactly when its image sieve of the base is
covering for `J`, so an inclusion `J ≤ K` of topologies on the base gives `J.over X ≤ K.over X`
with no condition on `X`.

## References

* [Stacks Project, Tag 021N](https://stacks.math.columbia.edu/tag/021N)
* [Stacks Project, Tag 0225](https://stacks.math.columbia.edu/tag/0225)
* [Stacks Project, Tag 022C](https://stacks.math.columbia.edu/tag/022C)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe v₂ v₁ u₂ u₁ u v

namespace AlgebraicGeometry

/-- A family of morphisms is a syntomic covering family in the sense of Tag 0225 exactly when its
presieve belongs to the precoverage of syntomic morphisms. -/
public theorem isSyntomicCovering_iff_mem_precoverage {T : Scheme.{u}} {I : Type v}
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
