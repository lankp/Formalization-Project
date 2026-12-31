/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/QuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.PropertiesOfSchemes.Dimension
import SchemeTheory.MoreOnMorphisms.CohenMacaulaySlice.FiberSequence

/-!
# Quasi-finite morphisms and the dimension of fibres

Let `f` be a morphism locally of finite type.

## Main results

* `AlgebraicGeometry.quasiFiniteAt_iff_fiberDimensionAt_eq_zero`: `f` is quasi-finite at `x` if and
  only if its fibre has dimension zero at `x`.
* `AlgebraicGeometry.locallyQuasiFinite_iff_relativeDimension_zero`: `f` is locally quasi-finite if
  and only if it has relative dimension zero.

## References

* [Stacks Project, Tag 0397](https://stacks.math.columbia.edu/tag/0397)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A discrete space is equidimensional. -/
private lemma equidimensional_of_discreteTopology
    (Y : Type*) [TopologicalSpace Y] [DiscreteTopology Y] :
    TopologicalSpace.Equidimensional Y := by
  intro Z hZ W hW
  obtain ⟨z, hz⟩ := hZ.1.nonempty; obtain ⟨w, hw⟩ := hW.1.nonempty
  let _ : Nonempty Z := ⟨⟨z, hz⟩⟩; let _ : Nonempty W := ⟨⟨w, hw⟩⟩
  let _ : DiscreteTopology Z := inferInstance; let _ : DiscreteTopology W := inferInstance
  exact (topologicalKrullDim_eq_zero_of_discreteTopology_nonempty (X := Z)).trans
    (topologicalKrullDim_eq_zero_of_discreteTopology_nonempty (X := W)).symm

/-- **Stacks 0397, at a point.** A morphism `f` locally of finite type is quasi-finite at `x` if and
only if the fibre through `x` has dimension zero at `x`. -/
@[stacks 0397 "pointwise characterization"]
public theorem quasiFiniteAt_iff_fiberDimensionAt_eq_zero
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (x : X) :
    quasiFiniteAt f x ↔
      topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = 0 := by
  let _ : IsLocallyNoetherian (f.fiber (f x)) :=
    DCAG.AlgebraicGeometry.isLocallyNoetherian_fiber f (f x)
  simpa only [topologicalKrullDimAt_eq_zero_iff_isIsolatedPoint] using
    (quasiFiniteAt_tfae f x).out 1 2

/-- **Stacks 0397, globally.** A morphism locally of finite type is locally quasi-finite if and only
if it has relative dimension zero. -/
@[stacks 0397 "global characterization"]
public theorem locallyQuasiFinite_iff_relativeDimension_zero
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] :
    LocallyQuasiFinite f ↔ RelativeDimension f 0 := by
  rw [locallyQuasiFinite_iff_isDiscrete_preimage_singleton]
  have key (s : S) : _root_.IsDiscrete (f ⁻¹' {s}) ↔ DiscreteTopology (f.fiber s) :=
    _root_.isDiscrete_iff_discreteTopology.trans (f.fiberHomeo s).discreteTopology_iff.symm
  constructor
  · intro hf s hs
    have := (key s).mp (hf s)
    refine ⟨equidimensional_of_discreteTopology (f.fiber s), ?_⟩
    let _ : Nonempty (f.fiber s) := hs
    exact topologicalKrullDim_eq_zero_of_discreteTopology_nonempty
  · intro hrel s
    refine (key s).mpr ?_
    rcases isEmpty_or_nonempty (f.fiber s) with _ | hs
    · infer_instance
    · have : IsLocallyNoetherian (f.fiber s) :=
        DCAG.AlgebraicGeometry.isLocallyNoetherian_fiber f s
      have : IsLocallyArtinian (f.fiber s) :=
        IsLocallyArtinian.of_topologicalKrullDim_le_zero (hrel s hs).2.le
      infer_instance

end AlgebraicGeometry
