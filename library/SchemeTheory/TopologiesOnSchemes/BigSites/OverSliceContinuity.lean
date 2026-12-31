/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/BigSites/OverSliceContinuity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.TopologiesOnSchemes.BigSites.ChangeOfBigSites
public import SchemeTheory.LimitsOfSchemes.CofilteredLimits.Basic
public import Preliminaries.CohomologyOnSites.Cech.ComplexAlongAFunctor
public import Preliminaries.SitesAndSheaves.Continuous.CoveringPullbacks
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import SchemeTheory.LimitsOfSchemes.Descending.InfiniteProducts
public import SchemeTheory.TopologiesOnSchemes.BigSites.Basic
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# The inclusion of a big site into all schemes is continuous

The coverings of a big site for one of the five topologies `τ` are coverings of schemes for `τ` and
for the fpqc topology, and the inclusion preserves fibre products.

## Main results

* `AlgebraicGeometry.coveringMorphismProperty_le_flat_inf_locallyOfFinitePresentation`: the covering
  morphisms of each `τ` are flat and locally of finite presentation.
* `AlgebraicGeometry.coverPreserving_schemeBelowInclusion`,
  `AlgebraicGeometry.isContinuous_schemeBelowInclusion`: the inclusion for the topology `τ`.
* `AlgebraicGeometry.coverPreserving_schemeBelowInclusion_fpqc`,
  `AlgebraicGeometry.isContinuous_schemeBelowInclusion_fpqc`: the inclusion for the fpqc topology.

## References

* [Stacks Project, Tag 022K](https://stacks.math.columbia.edu/tag/022K)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (τ : CoveringTopology) (B : BigSite.{u} τ) (S : Scheme.{u})
  (hS : S.size < cutoff τ B)

/-! ### Cover preservation of the inclusion of a big site into all schemes -/

/-- A covering morphism of any of the five topologies is flat and locally of finite presentation. -/
theorem coveringMorphismProperty_le_flat_inf_locallyOfFinitePresentation :
    coveringMorphismProperty τ ≤
      (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) := by
  cases τ with
  | fppf => exact le_rfl
  | syntomic => exact fun _ _ _ hf ↦ ⟨flat hf, locallyOfFinitePresentation hf⟩
  | smooth => exact fun _ _ f hf ↦ have : Smooth f := hf; ⟨inferInstance, inferInstance⟩
  | etale => exact fun _ _ f hf ↦ have : Etale f := hf; ⟨inferInstance, inferInstance⟩
  | zariski =>
      exact fun _ _ f hf ↦ have : IsOpenImmersion f := hf; ⟨inferInstance, inferInstance⟩

/-- The inclusion of a big site into all schemes is cover preserving for the topology generated
by a precoverage containing the image of every chosen covering family. -/
private theorem coverPreserving_schemeBelowInclusion_of_mem (K : Precoverage Scheme.{u})
    (h : ∀ {X : siteCategory B} (E : PreZeroHypercover.{u + 1} X), isCovering τ B ⟨X, E⟩ →
      (E.map (schemeBelowInclusion (cutoff τ B))).presieve₀ ∈ K X.obj) :
    CoverPreserving (siteTopology τ B) K.toGrothendieck (schemeBelowInclusion (cutoff τ B)) := by
  rw [siteTopology_eq_toGrothendieck]
  refine coverPreserving_of_generators _ (bigSitePrecoverage τ B) _ ?_
  intro X R hR
  obtain ⟨E, hE, rfl⟩ := (mem_bigSitePrecoverage_iff τ B).mp hR
  rw [← Sieve.generate_map_eq_functorPushforward, PreZeroHypercover.presieve₀,
    Presieve.map_ofArrows]
  exact Precoverage.generate_mem_toGrothendieck (h E hE)

/-- The inclusion of a big site into all schemes preserves coverings for the topology `τ`. -/
theorem coverPreserving_schemeBelowInclusion :
    CoverPreserving (siteTopology τ B)
      (Scheme.grothendieckTopology (coveringMorphismProperty τ))
      (schemeBelowInclusion (cutoff τ B)) :=
  coverPreserving_schemeBelowInclusion_of_mem τ B _ (mem_precoverage_of_isCovering τ B)

/-- The inclusion of a big site into all schemes takes coverings to fpqc coverings. -/
theorem coverPreserving_schemeBelowInclusion_fpqc :
    CoverPreserving (siteTopology τ B) Scheme.fpqcTopology.{u}
      (schemeBelowInclusion (cutoff τ B)) :=
  coverPreserving_schemeBelowInclusion_of_mem τ B _ fun E hE ↦
    le_trans
      (Scheme.precoverage_mono
        (coveringMorphismProperty_le_flat_inf_locallyOfFinitePresentation τ))
      Scheme.fppfPrecoverage_le_fpqcPrecoverage _ (mem_precoverage_of_isCovering τ B E hE)

/-! ### Continuity of the inclusion, and of the functor into the slice -/

/-- The inclusion of a big site into all schemes is continuous for the topology `τ`. -/
instance isContinuous_schemeBelowInclusion :
    (schemeBelowInclusion (cutoff τ B)).IsContinuous (siteTopology τ B)
      (Scheme.grothendieckTopology (coveringMorphismProperty τ)) :=
  have : Functor.PreservesOneHypercovers.{u + 1} (schemeBelowInclusion (cutoff τ B))
      (siteTopology τ B) (Scheme.grothendieckTopology (coveringMorphismProperty τ)) :=
    Functor.PreservesOneHypercovers.of_coverPreserving
      (coverPreserving_schemeBelowInclusion τ B)
  inferInstance

/-- The inclusion of a big site into all schemes is continuous for the fpqc topology. -/
instance isContinuous_schemeBelowInclusion_fpqc :
    (schemeBelowInclusion (cutoff τ B)).IsContinuous (siteTopology τ B)
      Scheme.fpqcTopology.{u} :=
  have : Functor.PreservesOneHypercovers.{u + 1} (schemeBelowInclusion (cutoff τ B))
      (siteTopology τ B) Scheme.fpqcTopology.{u} :=
    Functor.PreservesOneHypercovers.of_coverPreserving
      (coverPreserving_schemeBelowInclusion_fpqc τ B)
  inferInstance

end AlgebraicGeometry
