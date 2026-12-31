/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometric/BirationalIsomorphismLocusDVR.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.Geometric.BirationalIsomorphismLocus
public import SchemeTheory.Varieties.GeometricFieldChange.QuasiFiniteCodimensionOne

/-!
# Birational morphisms are isomorphisms near points with a discrete valuation ring as local ring

Let `f : Y ⟶ X` be a proper birational morphism with `X` Noetherian and `Y` reduced, and let `x` be
a point of `X` whose local ring is a discrete valuation ring.  Then `f` is an isomorphism over a
neighbourhood of `x`.

## Main results

* `AlgebraicGeometry.residueField_isAlgebraic_of_isBirational`: at a generic point of the source, a
  birational morphism induces an algebraic extension of residue fields.
* `AlgebraicGeometry.finite_preimage_singleton_of_isBirational_of_ringKrullDim_stalk_le_one`: a
  proper birational morphism has finite fibres over the points whose local ring is Noetherian of
  dimension at most one.
* `AlgebraicGeometry.exists_isIso_restrict_of_isDiscreteValuationRing`: `f` is an isomorphism over a
  neighbourhood of `x`.

## References

* [Stacks Project, Tag 0BFP](https://stacks.math.columbia.edu/tag/0BFP)
* [Stacks Project, Tag 0AB6](https://stacks.math.columbia.edu/tag/0AB6)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Topology

namespace AlgebraicGeometry

universe u

/-- At a generic point of an irreducible component of its source, a birational morphism induces an
algebraic extension of residue fields. -/
theorem residueField_isAlgebraic_of_isBirational
    {X Y : Scheme.{u}} (f : Y ⟶ X) (hf : IsBirational f) (η : Y)
    (hη : η ∈ genericPoints Y) :
    letI := (f.residueFieldMap η).hom.toAlgebra
    Algebra.IsAlgebraic (X.residueField (f η)) (Y.residueField η) := by
  let _ := (f.residueFieldMap η).hom.toAlgebra
  have : IsIso (f.stalkMap η) := hf.isIso_stalkMap η hη
  have : IsIso (f.residueFieldMap η) :=
    ((IsLocalRing.ResidueField.mapEquiv
      (asIso (f.stalkMap η)).commRingCatIsoToRingEquiv).toCommRingCatIso).isIso_hom
  refine Algebra.isAlgebraic_iff_isIntegral.mpr (Algebra.isIntegral_of_surjective fun z ↦ ?_)
  obtain ⟨w, rfl⟩ := (asIso (f.residueFieldMap η)).commRingCatIsoToRingEquiv.surjective z
  exact ⟨w, rfl⟩

/-- A proper birational morphism has a finite fibre over every point whose local ring is Noetherian
of dimension at most one. -/
theorem finite_preimage_singleton_of_isBirational_of_ringKrullDim_stalk_le_one
    {X Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f] (hf : IsBirational f) (x : X)
    [IsNoetherianRing (X.presheaf.stalk x)]
    (hdim : ringKrullDim (X.presheaf.stalk x) ≤ 1) :
    (f ⁻¹' {x}).Finite := by
  refine (f.isCompact_preimage_singleton x).finite ?_
  rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_isOpen_singleton]
  rintro ⟨y, rfl⟩
  rw [← (f.fiberHomeo (f y)).symm.isOpen_image, Set.image_singleton]
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mp
    (quasiFiniteAt_of_ringKrullDim_stalk_le_one f (f y) inferInstance hdim
      (Or.inl (residueField_isAlgebraic_of_isBirational f hf)) y rfl).2

/-- **Stacks Project, Tag 0BFP (2).** A proper birational morphism from a reduced scheme to a
Noetherian scheme is an isomorphism over a neighbourhood of every point whose local ring is a
discrete valuation ring. -/
theorem exists_isIso_restrict_of_isDiscreteValuationRing
    {X Y : Scheme.{u}} [IsNoetherian X] (f : Y ⟶ X) [IsProper f] [IsReduced Y]
    (hf : IsBirational f) (x : X) [IsDomain (X.presheaf.stalk x)]
    [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    ∃ U : X.Opens, x ∈ U ∧ IsIso (f ∣_ U) :=
  exists_isIso_restrict_of_finite_fiber_of_normal f hf x
    (finite_preimage_singleton_of_isBirational_of_ringKrullDim_stalk_le_one f hf x
      (IsDiscreteValuationRing.ringKrullDim_eq_one (X.presheaf.stalk x)).le)

end AlgebraicGeometry

end
